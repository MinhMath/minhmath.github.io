import unittest
from citation_identity import build_ledger, same_as_target


class CitationMetadataTests(unittest.TestCase):
    def test_current_title_and_link_keep_old_evidence(self):
        papers = [
            {"id": "target", "title": "A cited paper", "authors": ["Other Author"]},
            {"id": "new", "title": "New title", "hexagon": "2612.12345",
             "authors": ["Nhat Minh Doan"],
             "venue": "hexagon:2612.12345v5.",
             "current_version_url": "https://hexagonmath.org/2612.12345v5"},
        ]
        old = {"target": "target", "title": "Old title", "platform": "hexagon",
               "id": "2612.12345", "authors": "Nhat Minh Doan", "verified": True,
               "url": "https://hexagonmath.org/2612.12345v1",
               "evidence_url": "https://hexagonmath.org/2612.12345v1",
               "evidence_excerpt": "A cited paper"}
        ledger = build_ledger(papers, [old], {})
        row = ledger["citations"][0]
        self.assertEqual(row["title"], "New title")
        self.assertEqual(row["display_title"], "New title")
        self.assertEqual(row["current_version_url"], papers[1]["current_version_url"])
        self.assertEqual(row["evidence_title"], "Old title")
        self.assertEqual(row["evidence_url"], old["evidence_url"])
        self.assertEqual(row["evidence"][0]["title"], "Old title")
        self.assertEqual(ledger["counts"]["verified"], 1)
        newer = dict(old, title="New title", id="2612.12345v5",
                     evidence_url=papers[1]["current_version_url"],
                     checked_utc="2026-12-18")
        revised = build_ledger(papers, [old, newer], {})
        self.assertEqual(revised["counts"]["verified"], 1)
        self.assertEqual({e["title"] for e in revised["citations"][0]["evidence"]},
                         {"Old title", "New title"})

    def test_curated_display_title_and_link(self):
        row = {"target": "a", "title": "Earlier title", "platform": "hexagon",
               "id": "2612.12345", "verified": True}
        p = {"id": "a", "title": "Target"}
        metadata = {"platform": "hexagon", "id": "2612.12345", "title": "NEW TITLE",
                    "display_title": "New title", "current_version_url": "https://hexagonmath.org/2612.12345v3"}
        c = build_ledger([p], [row], {}, [metadata])["citations"][0]
        self.assertEqual(c["title"], "NEW TITLE")
        self.assertEqual(c["display_title"], "New title")
        self.assertEqual(c["current_version_url"], metadata["current_version_url"])

    def test_old_title_alias_not_a_citation_of_itself(self):
        p = {"id": "a", "title": "Current title", "aliases": ["Old title"],
             "authors": ["Nhat Minh Doan"]}
        row = {"target": "a", "title": "Old title", "authors": "Nhat Minh Doan",
               "platform": "openalex", "id": "W123"}
        self.assertTrue(same_as_target(p, row))
        self.assertFalse(same_as_target(p, dict(row, authors="Another Author")))
        self.assertEqual(build_ledger([p], [], {"citations": [row]})["counts"]["candidates"], 0)


if __name__ == "__main__":
    unittest.main()
