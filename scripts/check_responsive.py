#!/usr/bin/env python3
"""Exercise mobile and desktop layouts of the built personal site in Chromium."""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread
import shutil
import sys

from playwright.sync_api import sync_playwright


ROOT = Path(__file__).resolve().parents[1]
SCREENSHOTS = ROOT / "responsive-screenshots"


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def check_bounds(page, width, label):
    sizes = page.evaluate("""() => {
        const html = document.documentElement;
        const main = document.querySelector('main');
        const rect = main.getBoundingClientRect();
        return { viewport: innerWidth, document: html.scrollWidth, left: rect.left, right: rect.right };
    }""")
    assert sizes["viewport"] <= width + 1, (label, sizes)
    assert sizes["document"] <= width + 1, (label, sizes)
    assert sizes["left"] >= -1 and sizes["right"] <= width + 1, (label, sizes)


def check_number_alignment(page, label):
    entries = page.locator("tr[id^='paper-'] > td:first-child > .paper-copy:visible").evaluate_all("""(copies) =>
        copies.map(copy => {
            const number = copy.querySelector('.paper-number');
            const title = copy.querySelector('.paper');
            const meta = copy.querySelector('.paper-meta');
            const n = number.getBoundingClientRect(), t = title.getBoundingClientRect(), m = meta.getBoundingClientRect();
            const a = getComputedStyle(number), b = getComputedStyle(title);
            return {
                number: number.textContent,
                matchingFont: ['fontFamily', 'fontSize', 'fontWeight', 'lineHeight'].every(k => a[k] === b[k]),
                topAligned: Math.abs(n.top - t.top) <= 1,
                alignedText: Math.abs(m.left - t.left) <= 1,
                clearGutter: t.left >= n.right + 2,
                rightAligned: a.textAlign === 'end' || a.textAlign === 'right',
                right: n.right,
            };
        })""")
    assert entries and all(e["matchingFont"] and e["topAligned"] and e["alignedText"] and e["clearGutter"] and e["rightAligned"] for e in entries), (label, entries)
    assert max(e["right"] for e in entries) - min(e["right"] for e in entries) <= 1, (label, "number gutter", entries)


def check_home_geometry(page, label):
    geometry = page.evaluate("""() => {
        const rect = selector => document.querySelector(selector).getBoundingClientRect();
        const font = selector => getComputedStyle(document.querySelector(selector)).fontFamily;
        const intro = rect('.intro-copy'), question = rect('.intro-question'), actions = rect('.home-actions');
        const name = rect('.site-name'), theme = rect('.theme-toggle');
        const buttons = [...document.querySelectorAll('.home-actions > button')].map(b => b.getBoundingClientRect());
        return {
            leftAligned: Math.abs(name.left - intro.left) <= 1 && Math.abs(question.left - actions.left) <= 1 && Math.abs(intro.left - actions.left) <= 1,
            rightAligned: Math.abs(theme.right - intro.right) <= 1 && Math.abs(question.right - intro.right) <= 1 && actions.right <= intro.right + 1,
            singleRow: buttons.length === 4 && buttons.every(b => Math.abs(b.top - buttons[0].top) <= 1 && Math.abs(b.height - buttons[0].height) <= 1),
            nonOverlapping: buttons.every((b, i) => b.left >= actions.left - 1 && b.right <= actions.right + 1 && (!i || b.left >= buttons[i-1].right + 2)),
            compact: innerWidth < 768 || actions.width < intro.width * .95,
            sameFont: ['.site-name', '.theme-toggle', '.intro-question', '.home-primary'].every(s => font(s) === font('.intro-copy')),
        };
    }""")
    assert all(geometry.values()), (label, geometry)


def panel_color(page, selector):
    return page.locator(selector).evaluate("(el) => getComputedStyle(el).backgroundColor")


def capture(page, selector, name):
    target = page.locator(selector)
    target.scroll_into_view_if_needed()
    page.screenshot(path=SCREENSHOTS / (name + ".png"), animations="disabled")


def test_phone(browser, base, width, theme):
    context = browser.new_context(
        viewport={"width": width, "height": 844}, device_scale_factor=1,
        is_mobile=width < 768, has_touch=width < 768, color_scheme="dark" if theme == "night" else "light",
        reduced_motion="reduce",
    )
    # The test is about the local pages; avoid reporting analytics or loading external assets.
    context.route("**/*", lambda route: route.continue_() if route.request.url.startswith(base) else route.abort())
    page = context.new_page()
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    prefix = f"{width}-{theme}"
    page.goto(base + "/", wait_until="domcontentloaded")
    page.locator(f'html[data-theme="{theme}"]').wait_for(state="attached")
    check_bounds(page, width, prefix + " homepage")
    assert page.locator("#seminars").count() == 0
    assert page.get_by_text("Online seminars", exact=True).count() == 0
    assert page.locator(".email-toggle, .email-row").count() == 0
    assert page.locator(".home-actions > button.home-primary").count() == 4
    assert page.locator(".home-actions .action-arrow").count() == 0
    check_home_geometry(page, prefix)
    assert page.locator(".home-actions > button").evaluate_all("(buttons) => buttons.every(b => b.offsetHeight >= 44 && b.scrollWidth <= b.clientWidth + 1)")
    capture(page, ".intro-copy", prefix + "-homepage")
    questions = page.locator("#selected-questions")
    question_toggle = page.locator("#questions-toggle")
    assert questions.is_hidden()
    assert question_toggle.get_attribute("aria-expanded") == "false"
    assert page.locator("[data-related-papers]:visible").count() == 0
    if theme == "day":
        assert page.locator(".intro-question").evaluate("(el) => getComputedStyle(el).color") == "rgb(23, 23, 23)"
    question_toggle.click()
    questions.wait_for(state="visible")
    assert question_toggle.get_attribute("aria-expanded") == "true"
    check_bounds(page, width, prefix + " selected questions")
    capture(page, "#selected-questions", prefix + "-questions")
    question_toggle.click()
    questions.wait_for(state="hidden")
    question_toggle.click()
    questions.wait_for(state="visible")

    colors = []
    for i in range(3):
        control = page.locator("[data-related-papers]").nth(i)
        expected = control.get_attribute("data-related-papers").split()
        control.click()
        page.locator("#papers.showing-related-papers[open]").wait_for()
        page.locator("#paper-load").wait_for(state="hidden")
        assert not page.locator("#papers thead").count()
        assert not page.locator("#papers .related-papers-heading, #papers .related-result").count()
        visible_ids = page.locator("#papers tr[id^='paper-']:visible").evaluate_all("(rows) => rows.map(row => row.id.slice(6))")
        assert set(visible_ids) == set(expected), (prefix, i, visible_ids, expected)
        colors.append(panel_color(page, "#papers"))
        check_bounds(page, width, prefix + f" related {i+1}")
    assert len(set(colors)) == 1
    capture(page, "#papers", prefix + "-related")
    question_toggle.click()
    questions.wait_for(state="hidden")
    page.locator("#papers").wait_for(state="hidden")
    question_toggle.click()
    questions.wait_for(state="visible")
    page.locator("[data-related-papers]").first.click()
    page.locator("#papers.showing-related-papers[open]").wait_for()
    page.locator("#browse-papers").click()
    page.locator("#papers[open]:not(.showing-related-papers)").wait_for()
    questions.wait_for(state="hidden")
    assert question_toggle.get_attribute("aria-expanded") == "false"
    assert panel_color(page, "#main-paper-box") == colors[0]
    assert panel_color(page, "#ai-writing-box") != panel_color(page, "#main-paper-box")
    assert page.locator("#papers thead").count() == 0
    main_ids = page.locator("#paper-rows tr[id^='paper-']").evaluate_all("(rows) => rows.map(row => row.id)")
    assert main_ids == ["paper-pants","paper-filling","paper-ortho","paper-polygons","paper-arcs","paper-free","paper-arithmetic"]
    assert page.locator("#arxiv-paper-rows tr[id^='paper-']").evaluate_all("(rows) => rows.map(row => row.id)") == ["paper-farey","paper-graded","paper-DLN","paper-density","paper-DDD"]
    assert page.locator("#other-paper-rows tr[id^='paper-']").evaluate_all("(rows) => rows.map(row => row.id)") == ["paper-SSC","paper-markoff-abc"]
    assert page.get_by_role("heading", name="Publications", exact=True).count() == 1
    assert page.get_by_role("heading", name="arXiv papers", exact=True).count() == 1
    numbers = page.locator("tr[id^='paper-'] .paper-number").all_text_contents()
    assert numbers == [f"{i}." for i in range(1, len(numbers)+1)] and len(numbers) > 0, (prefix, numbers)
    assert page.locator("#main-paper-box").bounding_box()["y"] + page.locator("#main-paper-box").bounding_box()["height"] < page.locator("#ai-writing-box").bounding_box()["y"]
    writing_heading = page.get_by_role("heading", name="Hexagon preprints (under revision for arXiv submission)")
    assert writing_heading.count() == 1
    assert writing_heading.evaluate("(el) => el.scrollWidth <= el.clientWidth + 1"), prefix + " writings heading clips"
    assert page.locator("tr[id^='paper-'] .version-history").count() == 0
    check_number_alignment(page, prefix + " all papers")
    check_bounds(page, width, prefix + " all papers")
    capture(page, "#paper-rows tr:first-child", prefix + "-numbering")
    capture(page, "#ai-writing-heading", prefix + "-writings-heading")
    page.locator("#paper-rows .abstract-details > summary").first.click()
    page.locator("#paper-rows .abstract-details[open] .detail-content").wait_for()
    assert panel_color(page, "#paper-rows .abstract-details[open] .detail-content") != colors[0]
    check_bounds(page, width, prefix + " abstract")
    capture(page, "#paper-rows .abstract-details[open]", prefix + "-abstract")
    page.locator("#other-paper-rows .abstract-details > summary").first.click()
    page.locator("#other-paper-rows .abstract-details[open] .detail-content").wait_for()
    assert page.locator("#paper-rows .abstract-details[open]").count() == 0
    check_bounds(page, width, prefix + " AI-assisted abstract")

    for section in ("cv", "where-we-may-have-met"):
        toggle = page.locator(f'button[aria-controls="{section}"]')
        assert toggle.get_attribute("aria-expanded") == "false"
        toggle.click()
        page.locator(f"#{section}[open]").wait_for()
        page.locator("#papers").wait_for(state="hidden")
        assert toggle.get_attribute("aria-expanded") == "true"
        assert panel_color(page, "#" + section) == colors[0]
        check_bounds(page, width, prefix + " " + section)
        capture(page, ".home-actions", prefix + "-" + section)
        if section == "cv":
            image = page.locator(".cv-sheet > img").first
            image.scroll_into_view_if_needed()
            page.wait_for_function("() => { const img = document.querySelector('.cv-sheet > img'); return img.complete && img.naturalWidth > 0; }")
            assert image.evaluate("(el) => getComputedStyle(el).backgroundColor") == "rgb(255, 255, 255)"
            assert ("invert(1)" in image.evaluate("(el) => getComputedStyle(el).filter")) == (theme == "night")
            page.screenshot(path=SCREENSHOTS / (prefix + "-cv-page.png"), animations="disabled")
    for place, description in (("Nice, France", "Second year of my Master’s (M2)"), ("Hanoi, Vietnam", "International Master Program"), ("Ho Chi Minh City, Vietnam", "Lived there for several years"), ("Luxembourg", "PhD studies, University of Luxembourg"), ("Singapore", "SASEA Research Fellow, National University of Singapore")):
        assert page.locator(".meeting-list li").filter(has_text=place).filter(has_text=description).count() == 1
        assert page.locator(".travel-pin").filter(has=page.locator("title", has_text=place)).count() == 1
    meeting_entries = page.locator(".meeting-list li").all_text_contents()
    for date, previous, following in (("2024–2026 · Singapore", "March 2024 · Seoul", "December 2023 · Seoul"), ("2018–2022 · Luxembourg", "May 2018 · Nancy", "2016–2017 · Nice")):
        position = next(i for i, entry in enumerate(meeting_entries) if entry.strip().startswith(date))
        assert meeting_entries[position-1].strip().startswith(previous)
        assert meeting_entries[position+1].strip().startswith(following)
    assert page.locator("#cv-toggle").get_attribute("aria-expanded") == "false"
    page.locator("#meetings-toggle").click()
    page.locator("#where-we-may-have-met").wait_for(state="hidden")
    assert page.locator("#meetings-toggle").get_attribute("aria-expanded") == "false"

    page.goto(base + "/citations.html", wait_until="domcontentloaded")
    page.locator(".citation-toggle").first.wait_for()
    assert page.locator("thead, .paper-sort").count() == 0
    assert page.locator(".archive-description, .archive-back, .archive-resources").count() == 0
    assert page.locator("td.date").count() == 0
    assert page.locator("thead").get_by_text("Online / revised").count() == 0
    expected_ids = ["paper-pants","paper-filling","paper-ortho","paper-polygons","paper-arcs","paper-free","paper-arithmetic","paper-farey","paper-graded","paper-DLN","paper-density","paper-DDD","paper-SSC","paper-markoff-abc"]
    assert page.locator("tr[id^='paper-']").evaluate_all("(rows) => rows.map(row => row.id)") == expected_ids
    numbers = page.locator("tr[id^='paper-'] .paper-number").all_text_contents()
    assert numbers == [f"{i}." for i in range(1, len(numbers)+1)] and len(numbers) > 0, (prefix, numbers)
    assert page.locator("tbody .paper-section h2").all_text_contents() == ["Publications","arXiv papers","Hexagon preprints (under revision for arXiv submission)"]
    writing_heading = page.get_by_role("heading", name="Hexagon preprints (under revision for arXiv submission)")
    assert writing_heading.count() == 1
    assert writing_heading.evaluate("(el) => el.scrollWidth <= el.clientWidth + 1"), prefix + " archive heading clips"
    assert page.locator("tr[id^='paper-'] .version-history").count() == page.locator("tr[id^='paper-']").count()
    assert page.locator("tr[id^='paper-'] .version-entry").count() == page.locator("tr[id^='paper-']").count()
    assert page.locator("#paper-markoff-abc .version-entry a").get_attribute("href").endswith("2612.00839v5")
    assert page.locator("#paper-DDD .version-entry a").get_attribute("href").endswith("2612.27985v1")
    assert page.locator("#paper-SSC .version-entry a").last.get_attribute("href").endswith("2610.00298v2")
    assert page.locator("#paper-SSC .version-entry time").last.get_attribute("datetime") == "2026-12-27"
    check_number_alignment(page, prefix + " archive")
    check_bounds(page, width, prefix + " archive")
    assert page.locator(".citation-table").evaluate("(table) => Boolean(table.compareDocumentPosition(document.getElementById('paper-insights')) & Node.DOCUMENT_POSITION_FOLLOWING)")
    assert page.locator("#paper-insights").bounding_box()["y"] >= page.locator(".citation-table").bounding_box()["y"] + page.locator(".citation-table").bounding_box()["height"]
    capture(page, ".paper-insights", prefix + "-archive")
    first = page.locator(".citation-toggle").first
    row = first.get_attribute("aria-controls")
    first.click()
    page.locator("#" + row).wait_for()
    assert page.locator("#" + row + " .citation-list li").count() > 0
    check_bounds(page, width, prefix + " archive cited by")
    page.locator("[data-citation-year]").last.click()
    page.locator("#citation-year-records").wait_for()
    assert page.locator(".citation-year-audit li").count() == page.locator(".citation-year-audit li .abstract-details").count()
    year_abstract = page.locator(".citation-year-audit:not([hidden]) .abstract-details").first
    year_abstract.locator("summary").click()
    assert year_abstract.locator(".abstract-text").is_visible()
    assert year_abstract.locator(".abstract-text").inner_text().strip()
    assert page.locator(".citing-row .citation-list > li").count() == page.locator(".citing-row .citation-list > li > .citing-heading > .paper-copy > .abstract-details").count()
    assert page.locator("tr[id^='paper-'] .abstract-details").count() == page.locator("tr[id^='paper-']").count()
    check_bounds(page, width, prefix + " citation year abstract")
    check_bounds(page, width, prefix + " archive year")
    capture(page, "#" + row, prefix + "-archive-citing")

    page.goto(base + "/embed.html", wait_until="domcontentloaded")
    page.locator("#paper-rows tr[id^='paper-']").first.wait_for()
    assert page.locator("tr[id^='paper-']").evaluate_all("(rows) => rows.map(row => row.id)") == expected_ids
    assert page.locator("tbody .paper-section h2").all_text_contents() == ["Publications","arXiv papers","Hexagon preprints (under revision for arXiv submission)"]
    assert page.locator("thead").count() == 0
    assert page.locator("td.date").count() == 0
    numbers = page.locator("tr[id^='paper-'] .paper-number").all_text_contents()
    assert numbers == [f"{i}." for i in range(1, len(numbers)+1)] and len(numbers) > 0, (prefix, numbers)
    assert page.locator("tr[id^='paper-'] .version-history").count() == 0
    check_number_alignment(page, prefix + " embed")
    check_bounds(page, width, prefix + " embed")
    for path in ("/markoff-uniqueness.html", "/markoff-abc-259.html", "/markoff-abc-267.html", "/markoff-abc-279.html", "/markoff-abc-487.html", "/o/", "/o/#bs", "/o/#bridgeman", "/o/bridgeman-fisher.html"):
        response = page.goto(base + path, wait_until="domcontentloaded")
        assert response is None or response.ok, (prefix, path)
        page.locator(f'html[data-theme="{theme}"]').wait_for(state="attached")
        check_bounds(page, width, prefix + " " + path)
        aligned = page.evaluate("""() => {
            const header = document.querySelector('.site-header').getBoundingClientRect();
            const main = document.querySelector('main').getBoundingClientRect();
            return Math.abs(header.left - main.left) <= 1 && Math.abs(header.right - main.right) <= 1;
        }""")
        assert aligned, (prefix, path, "header alignment")
        if path == "/markoff-uniqueness.html":
            capture(page, "main h1", prefix + "-markoff")
        if path == "/o/":
            capture(page, "main h1", prefix + "-notes")
    assert not errors, (prefix, errors)
    print(f"PASS {prefix}: homepage, 3 related views, full papers and numbering, abstract, CV, meetings, archive, citing records, yearly details, embed, research pages", flush=True)
    context.close()


def test_webkit_home(browser, base, width, theme):
    context = browser.new_context(
        viewport={"width": width, "height": 844},
        device_scale_factor=1, is_mobile=width < 768, has_touch=width < 768,
        color_scheme="dark" if theme == "night" else "light",
        reduced_motion="reduce",
    )
    context.route("**/*", lambda route: route.continue_() if route.request.url.startswith(base) else route.abort())
    page = context.new_page()
    prefix = f"webkit-{width}-{theme}"
    page.goto(base + "/", wait_until="domcontentloaded")
    page.locator(f'html[data-theme="{theme}"]').wait_for(state="attached")
    check_home_geometry(page, prefix)
    check_bounds(page, width, prefix)
    assert page.locator(".email-row, .email-toggle").count() == 0
    assert page.locator(".home-actions > button").count() == 4
    capture(page, ".home-actions", prefix + "-homepage")
    page.locator("#browse-papers").click()
    page.locator("#papers[open]").wait_for()
    assert page.locator("tr[id^='paper-'] .version-history").count() == 0
    check_number_alignment(page, prefix)
    check_bounds(page, width, prefix + " papers")
    capture(page, "#paper-rows tr:first-child", prefix + "-numbering")
    page.locator("#cv-toggle").click()
    page.locator("#cv[open]").wait_for()
    page.locator("#papers").wait_for(state="hidden")
    page.locator("#meetings-toggle").click()
    page.locator("#where-we-may-have-met[open]").wait_for()
    page.locator("#cv").wait_for(state="hidden")
    print(f"PASS {prefix}: shared margins, fonts, four compact buttons in one row, paper numbering, CV and meetings", flush=True)
    context.close()


def main():
    SCREENSHOTS.mkdir(exist_ok=True)
    server = ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=ROOT / "docs"))
    Thread(target=server.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{server.server_port}"
    try:
        with sync_playwright() as playwright:
            if "--webkit" in sys.argv:
                browser = playwright.webkit.launch(headless=True)
                for width in (320, 390, 768, 1024, 1280, 1440):
                    for theme in ("day", "night"):
                        test_webkit_home(browser, base, width, theme)
                browser.close()
            else:
                chrome = shutil.which("google-chrome") or shutil.which("chromium")
                options = {"headless": True, "args": ["--no-sandbox"]}
                if chrome:
                    options["executable_path"] = chrome
                browser = playwright.chromium.launch(**options)
                for width in (320, 390, 430, 768, 1024, 1280, 1440):
                    for theme in ("day", "night"):
                        test_phone(browser, base, width, theme)
                browser.close()
    finally:
        server.shutdown()


if __name__ == "__main__":
    main()
