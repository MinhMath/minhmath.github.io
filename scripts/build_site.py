#!/usr/bin/env python3
"""Build the personal homepage from the shared publication catalogue."""
import html
import json
import hashlib
from datetime import date
import re
from shutil import copyfile
from pathlib import Path
from meetings_map import meetings_map
ROOT=Path(__file__).resolve().parents[1]
DOCS=ROOT/'docs'
BASE='https://minhmath.github.io/'
LEGACY=DOCS/'Nhat-Minh-Doan.github.io'

GOOGLE_TAG = '''<!-- Google tag -->
<script>
 (function(){
  var excluded=window['ga-disable-G-0R548MHC6P']===true;
  var url=new URL(window.location.href);
  var preference=url.searchParams.get('exclude_me');
  var ownerActivation=url.searchParams.get('owner_dashboard')==='1';
  if(preference==='1'||ownerActivation)excluded=true;
  try{
   if(preference==='1'||ownerActivation)localStorage.setItem('nhat-minh-doan:analytics-excluded','1');
   if(preference==='0')localStorage.removeItem('nhat-minh-doan:analytics-excluded');
   excluded=excluded||localStorage.getItem('nhat-minh-doan:analytics-excluded')==='1';
  }catch(error){}
  if(preference!==null){
   url.searchParams.delete('exclude_me');
   window.history.replaceState(null,'',url.pathname+url.search+url.hash);
  }
  window.nhatMinhAnalyticsExcluded=excluded;
  window['ga-disable-G-0R548MHC6P']=excluded;
  window.dataLayer = window.dataLayer || [];
  window.gtag=function(){window.dataLayer.push(arguments);};
  if(excluded)return;
  gtag('js', new Date());
  var tag=document.createElement('script');
  tag.async=true;
  tag.src='https://www.googletagmanager.com/gtm.js?id=GTM-NMHRF7PC';
  document.head.appendChild(tag);
 })();
</script>
<!-- End Google tag -->'''

def add_google_tag(page):
 # Redirect aliases are measured on their destination page.
 if re.search(r"""<meta\b[^>]*http-equiv=["']refresh["']""",page,re.I):
  return page
 page=re.sub(r'\n?<!-- Google tag -->.*?<!-- End Google tag -->', '', page, flags=re.S)
 anchor=r'(<meta\b[^>]*charset=[^>]*>)' if re.search(r'<meta\b[^>]*charset=',page,re.I) else r'(<head\b[^>]*>)'
 tagged,count=re.subn(anchor,lambda match:match[1]+'\n'+GOOGLE_TAG,page,count=1,flags=re.I)
 if count!=1:raise ValueError('Cannot find the page head for Google Analytics')
 return tagged

def escape(value):return html.escape(str(value),quote=True)

def asset_revision(name):return hashlib.sha256((DOCS/'assets'/name).read_bytes()).hexdigest()[:12]

def external(url,label):return f'<a href="{escape(url)}" target="_blank" rel="noopener noreferrer">{escape(label)}</a>'

def url(p):
 if p.get('current_version_url'):return p['current_version_url']
 for field,base in [('doi','https://doi.org/'),('arxiv','https://arxiv.org/abs/'),('hexagon','https://hexagonmath.org/')]:
  if p.get(field):return base+p[field]
 return '#'

def build_legacy_paths():
 for source in DOCS.rglob('*'):
  if LEGACY in source.parents or not source.is_file() or source==DOCS/'404.html':
   continue
  relative=source.relative_to(DOCS)
  destination=LEGACY/relative
  destination.parent.mkdir(parents=True,exist_ok=True)
  if source.suffix!='.html':
   copyfile(source,destination)
   continue
  path=relative.as_posix()
  target=BASE+path.removesuffix('index.html')
  if path=='homepage/index.html':target=BASE
  destination.write_text(f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>Nhat Minh Doan</title>
<link rel="canonical" href="{escape(target)}">
<script>location.replace({json.dumps(target)} + location.search + location.hash);</script>
<noscript><meta http-equiv="refresh" content="0;url={escape(target)}"></noscript>
</head><body><a href="{escape(target)}">Continue to the new address</a></body></html>
''',encoding='utf-8')

def header():
 return f'''<a class="skip-link" href="#main">Skip to main content</a>
<header class="site-header">
 <a class="site-name" href="/"><span class="site-avatar"><img class="site-portrait" src="/assets/portrait.png?v={asset_revision('portrait.png')}" width="33" height="41" alt=""></span>Nhat Minh Doan (Đoàn Nhật Minh)</a>
</header>'''

def static_abstract(p):
 abstract=(p.get('abstract') or '').strip()
 if not abstract:return ''
 paper_id=escape(p['id'])
 title=escape(p.get('display_title',p['title']))
 links=[external(p.get('abstract_source') or url(p),'Abstract summary' if p.get('abstract_kind')=='summary' else 'Source')]
 links.extend(external(href,label) for label,href in p.get('paper_links',{}).items())
 if p.get('abstract_license'):links.append(external(p['abstract_license'],'CC BY 4.0'))
 permalink=f'<a href="{BASE}#abstract-{paper_id}" class="abstract-permalink" aria-label="Permanent link to abstract: {title}">Permalink</a>'
 source=' · '.join([*links,permalink])
 return (f'<details class="abstract-details" name="paper-abstract"><summary><span class="abstract-read">Read abstract</span>'
         f'<span class="abstract-hide">Hide abstract</span><span class="visually-hidden"> for {title}</span></summary>'
         f'<div class="detail-content"><div class="abstract-text" id="abstract-{paper_id}">{escape(abstract)}</div>'
         f'<div class="abstract-source">{source}</div></div></details>')

def version_history(p):
 entries=[]
 for v in p.get('version_history',[]):
  try:
   posted=date.fromisoformat(v['date'])
   platform=escape(v['platform'])
   source=external(v['url'],v['label']).replace(' rel="noopener noreferrer"',' rel="noopener noreferrer" title="'+platform+' version record"',1)
   entries.append((posted, f'<span class="version-entry">{source} <time datetime="{escape(v["date"])}">({posted.day} {posted:%b %Y})</time></span>'))
  except (KeyError, ValueError):
   continue
 return '<div class="version-history" aria-label="Latest version">'+sorted(entries,key=lambda entry:entry[0])[-1][1]+'</div>' if entries else ''

PAPER_SECTIONS=('Publications','arXiv papers','Hexagon preprints (under revision for arXiv submission)')

def paper_group(p):
 return 0 if p.get('doi') else 1 if p.get('arxiv') else 2

def paper_order(p):
 group=paper_group(p)
 if group==0:
  return f"{int(p.get('year') or 0):04d}.{int(p.get('display_number') or 0):06d}"
 return p.get('arxiv' if group==1 else 'hexagon') or p.get('first_online','')

def paper_sections(papers):
 return [(title,sorted((p for p in papers if paper_group(p)==index),key=lambda p:(paper_order(p),p['id']))) for index,title in enumerate(PAPER_SECTIONS)]

def paper_rows(papers,grouped=True,show_citations=False,start=1):
 # The static publication list remains usable without JavaScript.
 ledger_path=DOCS/'ledger.json'
 counts={}
 if show_citations and ledger_path.is_file():
  for citation in json.loads(ledger_path.read_text(encoding='utf-8')).get('citations',[]):
   if citation.get('verified') or citation.get('listing_confirmed'):
    key=citation.get('target')
    counts[key]=counts.get(key,0)+1
 ordered=sorted(papers,key=lambda p:(paper_group(p),paper_order(p),p['id']))
 def punctuate(value):
  value=str(value or '').strip()
  return value if not value or value[-1] in '.!?' else value+'.'
 def row(p,number):
  title=punctuate(p.get('display_title',p['title']))
  byline=', '.join(p.get('authors',[]))
  venue=punctuate(p.get('venue',''))
  meta=escape(byline)+(', ' if byline and venue else '')+(f'<em>{escape(venue)}</em>' if venue else '')
  if p.get('subject_codes'):meta+=' · '+escape(' · '.join(p['subject_codes']))
  update=p.get('research_update')
  research_update=(f'<div class="paper-meta research-update">{escape(update["text"])} {external(update["url"],update["label"])}</div>' if update else '')
  count=counts.get(p['id'],0) if ledger_path.is_file() else 0
  count_text=str(count) if count else '<span class="empty">—</span>'
  history=version_history(p) if show_citations else ''
  citation_cell=f'<td class="citation-count">{count_text}</td>' if show_citations else ''
  return (f'<tr id="paper-{escape(p["id"])}"><td><div class="paper-copy"><span class="paper-number">{number}.</span>'
          f'<div class="paper">{external(url(p),title)}</div><div class="paper-meta">{meta}</div>{research_update}{history}{static_abstract(p)}'
          f'</div></td>{citation_cell}</tr>')
 if not grouped:return '\n'.join(row(p,i) for i,p in enumerate(ordered,start))
 rows=[]
 number=start
 for title,section in paper_sections(ordered):
  if not section:continue
  rows.append(f'<tr class="paper-section"><td colspan="{2 if show_citations else 1}"><h2>{escape(title)}</h2></td></tr>')
  rows.extend(row(p,i) for i,p in enumerate(section,number))
  number+=len(section)
 return '\n'.join(rows)

def papers_table(papers,grouped=True,show_citations=False):
 citation_columns='<colgroup><col><col class="citation-column"></colgroup>' if show_citations else ''
 table_class='citation-table' if show_citations else 'publication-table'
 return f'''<div id="paper-load" class="paper-load" hidden>
 <span id="paper-load-status" role="status"></span>
 <button id="paper-load-retry" type="button" hidden>Try again</button>
</div>
<table class="{table_class}" aria-label="List of papers">{citation_columns}<tbody id="paper-rows">{paper_rows(papers,grouped,show_citations)}</tbody></table>'''

def papers_panel(papers):
 (_,main),(_,arxiv),(_,other)=paper_sections(papers)
 return f'''<div class="papers-content">
<div id="paper-load" class="paper-load" hidden>
 <span id="paper-load-status" role="status"></span>
 <button id="paper-load-retry" type="button" hidden>Try again</button>
</div>
<section class="publication-box" id="main-paper-box" aria-labelledby="publications-heading">
 <h2 class="bibliography-heading" id="publications-heading">Publications</h2>
 <table class="publication-table" aria-labelledby="publications-heading"><tbody id="paper-rows">{paper_rows(main,grouped=False)}</tbody></table>
</section>
<section class="publication-box" id="arxiv-paper-box" aria-labelledby="arxiv-heading"{' hidden' if not arxiv else ''}>
 <h2 class="bibliography-heading" id="arxiv-heading">arXiv papers</h2>
 <table class="publication-table" aria-labelledby="arxiv-heading"><tbody id="arxiv-paper-rows">{paper_rows(arxiv,grouped=False,start=len(main)+1)}</tbody></table>
</section>
<section class="publication-box ai-writing-box" id="ai-writing-box" aria-labelledby="ai-writing-heading"{' hidden' if not other else ''}>
 <h2 id="ai-writing-heading">Hexagon preprints (under revision for arXiv submission)</h2>
 <table class="publication-table" aria-labelledby="ai-writing-heading"><tbody id="other-paper-rows">{paper_rows(other,grouped=False,start=len(main)+len(arxiv)+1)}</tbody></table>
</section>
<p class="citation-archive-link"><a href="/citations.html">Citation archive</a></p>
</div>'''

def featured_papers(papers):
 selected=[
  ('length-multiplicity', 'For a given self-intersection number k, how many distinct closed geodesics can have the same length?', ('DLN', 'SSC', 'markoff-abc')),
  ('geodesic-counts', 'Among hyperbolic surfaces of a fixed topological type, which ones have asymptotically the fewest simple closed geodesics?', ('DDD',)),
  ('length-ratios', 'Can we prescribe ratios between geodesic lengths by changing the surface a little?', ('density',)),
 ]
 papers_by_id={paper['id']:paper for paper in papers}
 cards=[]
 for key,question,paper_ids in selected:
  related=[paper_id for paper_id in paper_ids if (papers_by_id.get(paper_id, {}).get('abstract') or '').strip()]
  if not related:
   continue
  paper_ids_attr=escape(' '.join(related))
  cards.append(f'''<article class="featured-paper" aria-labelledby="featured-question-{key}">
    <h3 id="featured-question-{key}">{escape(question)}</h3>
    <a class="featured-action" href="#related-{key}" data-related-papers="{paper_ids_attr}" aria-controls="papers" aria-expanded="false" aria-describedby="featured-question-{key}">Related papers <span aria-hidden="true">→</span></a>
    <noscript><a class="featured-action" href="#abstract-{escape(related[0])}">Browse papers <span aria-hidden="true">→</span></a></noscript>
   </article>''')
 if not cards:
  return ''
 return f'''<section id="selected-questions" class="featured-papers" aria-labelledby="questions-toggle" hidden>
  <div class="featured-grid">
   {''.join(cards)}
  </div>
 </section>'''

def papers_embed(papers):
 return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>List of papers — Nhat Minh Doan</title>
<link rel="canonical" href="{BASE}">
<link rel="stylesheet" href="assets/site.css?v={asset_revision('site.css')}">
<link rel="stylesheet" href="assets/papers.css?v={asset_revision('papers.css')}">
<script defer src="assets/site.js?v={asset_revision('site.js')}" data-catalogue="papers.json"></script>
<script defer src="assets/papers.js?v={asset_revision('papers.js')}"></script>
</head><body class="papers-embed"><main class="papers-content">
<h1 class="paper-list-heading">List of papers</h1>
{papers_table(papers)}
<p class="citation-archive-link"><a href="/citations.html">Citation archive</a></p>
</main></body></html>
'''

def citation_archive(papers):
 return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Citation archive — Nhat Minh Doan</title>
<link rel="canonical" href="{BASE}citations.html">
<link rel="stylesheet" href="assets/site.css?v={asset_revision('site.css')}">
<link rel="stylesheet" href="assets/papers.css?v={asset_revision('papers.css')}">
<script defer src="assets/site.js?v={asset_revision('site.js')}" data-catalogue="papers.json"></script>
<script defer src="assets/papers.js?v={asset_revision('papers.js')}"></script>
</head><body class="citation-archive">
{header()}
<main id="main" class="content-width archive-content papers-content" tabindex="-1">
 <h1>Citation archive</h1>
 {papers_table(papers,show_citations=True)}
 <section class="paper-insights" id="paper-insights" aria-label="Citation history and co-authors" hidden>
 <section class="insight-box" aria-labelledby="coauthors-heading">
  <h2 id="coauthors-heading">Co-authors</h2>
  <ul class="coauthor-list" id="coauthor-list"></ul>
 </section>
 <section class="insight-box" aria-labelledby="citation-chart-heading">
  <div class="insight-heading"><h2 id="citation-chart-heading">Citations by year</h2><div class="totals" id="totals" aria-label="Citation totals"></div></div>
  <div id="citation-chart"></div>
  <div class="citation-audit" id="citation-year-records" hidden></div>
 </section>
</section>
</main></body></html>
'''

def meetings_panel():
 meetings=[
  ('26 July–6 August 2027', 'Singapore', 'Perspectives in Teichmüller Theory, IMS–NUS (upcoming)', 'https://ims.nus.edu.sg/events/teichmuellertheory/'),
  ('18–22 January 2027', 'Nha Trang, Vietnam', 'Vietnam–Korea Joint Meeting on Algebra, Geometry and Topology (upcoming)', 'https://math.ac.vn/conference/vietnam-korea-joint-meeting-on-algebra-geometry-and-topology'),
  ('August–September 2026', 'Shijiazhuang, China', 'Hyperbolic 2026 at Hebei Normal University', 'https://ahdoc.github.io/hyperbolic2026shijiazhuang/abstract'),
  ('July–August 2026', 'Jeju, South Korea', '2K-GATE Conference III', 'https://sites.google.com/view/2k-gate-workshop-3/home'),
  ('June 2026', 'Hanoi, Vietnam', 'Seminar, Thang Long Institute of Mathematics and Applied Sciences', None),
  ('May 2026', 'Singapore', 'McShane–Rivin Norm Balls and Simple-Length Multiplicities, NUS Topology, Geometry and Dynamics Seminar', 'https://www.math.nus.edu.sg/category/events/colloquia-seminars/topology-geometry-dynamics/page/2/'),
  ('April 2026', 'Lausanne, Switzerland', 'Geometry and Spectra of Compact Riemann Surfaces, EPFL', 'https://bernoulli.epfl.ch/programs/the-geometry-and-spectra-of-hyperbolic-surfaces-and-other-manifolds/'),
  ('April 2026', 'Hefei, China', 'Teichmüller Theory and Related Topics', 'https://shinpeibaba.com/Teichmueller2026/main.php'),
  ('March 2026', 'Chengdu, China', 'Geometry and Topology Seminar, Southwest Jiaotong University', 'https://faculty.swjtu.edu.cn/lixiaobin1/zh_CN/article/363471/content/1862.htm'),
  ('August 2025', 'Singapore', 'Arithmetic Dynamics and Diophantine Geometry, IMS–NUS', 'https://ims.nus.edu.sg/events/arithmeticdynamics/'),
  ('July 2025', 'Phú Thọ, Vietnam', 'Workshop on Geometry and Related Topics', None),
  ('June 2025', 'Hanoi, Vietnam', 'VIASM–ICTP Summer School on Quantum Topology and Hyperbolic Geometry', 'https://www.viasm.edu.vn/en/hdkh/School-Topo-Geo-2025?userkey=program'),
  ('June 2025', 'Phú Quốc, Vietnam', 'Conference on Quantum Topology and Hyperbolic Geometry, VIASM–Clay', 'https://viasm.edu.vn/en/hdkh/Conf-Topo-Geo-2025'),
  ('April 2025', 'Singapore', 'Graduate Student Seminar, NUS', None),
  ('March 2025', 'Creswick, Australia', 'Teichmüller Theory and Flat Structures, MATRIX', 'https://www.matrix-inst.org.au/events/teichmuller-theory-and-flat-structures/'),
  ('March 2025', 'Singapore', 'Workshop on Dynamics and Related Topics, IMS–NUS', 'https://ims.nus.edu.sg/events/dynamicstopics/'),
  ('January 2025', 'Hanoi, Vietnam', 'Geometry and Dynamics in Low Dimensions', 'https://math.ac.vn/conference/gdld2025'),
  ('September 2024', 'Vĩnh Phúc, Vietnam', 'Gặp gỡ Toán học 2024, workshop for early-career researchers', 'https://math.ac.vn/conference/GGTH2024'),
  ('June 2024', 'Singapore', 'Computational Aspects of Thin Groups, IMS–NUS', 'https://ims.nus.edu.sg/events/computational-aspects-of-thin-groups/'),
  ('May 2024', 'Osaka, Japan', 'IMVAST–OCAMI Joint Conference on Selected Areas in Mathematics', 'https://math.ac.vn/en/conference/imvastocami2024'),
  ('March 2024', 'Seoul, South Korea', 'Geometry and Topology Seminar, KIAS', 'https://www.kias.re.kr/kias/activities/seminars/view.do?edate=&menuNo=402021&mjrcdnm=&pageIndex=1&schoolsCd=M&sdate=2024-03-09&seqno=PGN1720240318-0001'),
  ('2024–2026', 'Singapore', 'SASEA Research Fellow, National University of Singapore', None),
  ('December 2023', 'Seoul, South Korea', 'Hyperbolic Geometry of Numbers, KIAS', 'https://sites.google.com/view/hygen2023'),
  ('September 2023', 'Quy Nhơn, Vietnam', 'Topology of Singularities and Related Topics, JSPS–VAST', 'https://sites.google.com/keio.jp/jv2021-2024/jv2023-workshop'),
  ('August 2023', 'Hạ Long, Vietnam', 'Topics in Contemporary Differential Geometry, VIASM–ICTP Summer School workshop', 'https://indico.ictp.it/event/10196/session/7/'),
  ('August 2023', 'Hanoi, Vietnam', 'VIASM–ICTP Summer School on Differential Geometry', 'https://indico.ictp.it/event/10196/'),
  ('April 2023', 'Hà Tĩnh, Vietnam', 'Mathematics and Related Fields, Hà Tĩnh University', 'https://htu.edu.vn/tin-t%E1%BB%A9c-s%E1%BB%B1-ki%E1%BB%87n/1500-h%E1%BB%99i-th%E1%BA%A3o-khoa-h%E1%BB%8Dc-%E2%80%9Cto%C3%A1n-h%E1%BB%8Dc-v%C3%A0-c%C3%A1c-ng%C3%A0nh-li%C3%AAn-quan%E2%80%9D?highlight=WyJ2aVx1MWVjN3QiXQ%3D%3D'),
  ('December 2022', 'Hanoi, Vietnam', 'JSPS–VAST Joint Research Workshop', 'https://sites.google.com/keio.jp/jv2021-2024/jv2022-workshop-in-hanoi'),
  ('November 2022', 'Hanoi, Vietnam', 'Algebra and Number Theory Seminar, Institute of Mathematics, VAST', None),
  ('October 2022', 'Phú Thọ, Vietnam', 'Geometry, Analysis and Applications', 'https://math.ac.vn/en/conference/hoi-thao-khoa-hoc-hinh-hoc-giai-tich-va-ung-dung'),
  ('September 2022', 'Singapore', 'Measuring Pants, NUS Topology and Geometry Seminar', 'https://www.math.nus.edu.sg/category/events/colloquia-seminars/topology-geometry-dynamics/page/14/'),
  ('August 2022', 'Vĩnh Phúc, Vietnam', 'Gặp gỡ Toán học 2022, workshop for early-career researchers', 'https://maths.hpu2.edu.vn/hoi-thao-khoa-hoc-cap-khoa--gap-go-toan-hoc-2022--hoi-thao-khoa-hoc-cac-nha-nghien-cuu-tre--thanh-cong-ruc-ro.html'),
  ('April 2022', 'Online', 'Japan–Vietnam Singularity Seminar, Institute of Mathematics, VAST', 'https://sites.google.com/view/math-seminars-conferences'),
  ('March 2022', 'Online', 'Mostly Teichmüller Spaces Seminar, Queens College, CUNY', 'https://dragomirsaric.com/mts-seminar/'),
  ('January 2022', 'Luxembourg', 'Geometry Winter Workshop and PhD defence, University of Luxembourg', None),
  ('', None, 'During the COVID-19 pandemic, I spent one year in Luxembourg and one year in Ho Chi Minh City.', None),
  ('November 2021', 'Online', 'Topology and Geometry Seminar, Institute of Mathematics, VAST', None),
  ('October 2021', 'Online', 'Topology and Geometry Seminar, Vietnam National University, Ho Chi Minh City', None),
  ('October 2020', 'Online', 'PhD Away Days, University of Luxembourg', None),
  ('May 2020', 'Online', 'PhD Seminar, University of Luxembourg', None),
  ('January 2020', 'Luxembourg', 'Lost in Translation Surfaces, University of Luxembourg', 'https://math.uni.lu/geometry/sos2020/'),
  ('October 2019', 'Bordeaux, France', 'PhD Away Days, University of Luxembourg and University of Bordeaux', 'https://math.uni.lu/docsem/f/away_days2019/2019-PhDAwayDays_Abstracts.pdf'),
  ('July 2019', 'Chiang Mai, Thailand', 'Combinatorial and Algebraic Aspects of Geometric Structures, Chiang Mai University', 'https://www.math.science.cmu.ac.th/lst/Poster2019-05-13.pdf'),
  ('July 2019', 'Luxembourg', 'Interactions between Hyperbolic Geometry and Number Theory, University of Luxembourg', 'https://gaati.org/rahm/InteractionsConference/'),
  ('May 2019', 'Barcelona, Spain', 'Advanced Course on Geometry, Topology and Algebra, Centre de Recerca Matemàtica', 'https://www.crm.cat/wp-content/uploads/2020/07/Memoria2019web.pdf#page=62'),
  ('August 2018', 'Les Diablerets, Switzerland', 'Geometry and Dynamics on Hyperbolic Surfaces, CUSO', 'https://www.cuso.ch/fileadmin/cuso/rapports_annuels/Rapport_CUSO_2018.pdf'),
  ('June 2018', 'Luxembourg', 'QUANTMOD2, Quantization and Moduli Spaces', 'https://math.uni.lu/quantmod/part.html'),
  ('May 2018', 'Heidelberg, Germany', 'PhD Away Days, University of Luxembourg', 'https://math.uni.lu/docsem/away_days/2018.html'),
  ('May 2018', 'Nancy, France', 'Structures on Surfaces (SoS) Kick-off Meeting, Inria–LORIA', 'https://sos.loria.fr/kickoff.html'),
  ('2018–2022', 'Luxembourg', 'PhD studies, University of Luxembourg', None),
  ('2016–2017', 'Nice, France', 'Second year of my Master’s (M2), University of Nice Sophia Antipolis', None),
  ('2015–2016', 'Hanoi, Vietnam', 'First year of my Master’s (M1), International Master Program', None),
  ('September 2015', 'Hanoi, Vietnam', 'Number Theory from Classical to Modern, VIASM Summer School', 'https://www.viasm.edu.vn/hdkh/sm-lts?userkey=danh-sach-dai-bieu'),
  ('Until 2015', 'Ho Chi Minh City, Vietnam', 'Lived there for several years, including my undergraduate studies at the University of Education', None),
 ]
 rows=[
  f'    <li>{escape(date)} · <strong>{escape(place)}</strong> — {external(href,event) if href else escape(event)}</li>'
  if place is not None else f'    <li class="meeting-note">{escape(event)}</li>'
  for date,place,event,href in meetings
 ]
 return meetings_map()+'\n'+'\n'.join(['   <ul class="meeting-list">', *rows, '   </ul>'])

def cv_panel(papers):
 manifest=json.loads((DOCS/'assets/cv-pages.json').read_text())
 if manifest['pdf_sha256']!=hashlib.sha256((DOCS/'assets/cv.pdf').read_bytes()).hexdigest():
  raise ValueError('Render the CV pages again after changing the PDF')
 sheets=[]
 link_labels={}
 for paper in papers:
  link_labels[url(paper)]=paper.get('display_title',paper['title'])
  if paper.get('arxiv'):link_labels['https://arxiv.org/abs/'+paper['arxiv']]='arXiv version: '+paper.get('display_title',paper['title'])
 for number,page in enumerate(manifest['pages'],1):
  file=page['file']
  links=[]
  for link in page.get('links',[]):
   x1,y1,x2,y2=link['rect'];width=page['width'];height=page['height'];href=link['url']
   if not href.startswith(('https://','http://','mailto:')):continue
   label=link_labels.get(href,href.removeprefix('mailto:'))
   position=f'left:{100*x1/width:.5f}%;top:{100*(height-y2)/height:.5f}%;width:{100*(x2-x1)/width:.5f}%;height:{100*(y2-y1)/height:.5f}%'
   links.append(f'<a class="cv-link" href="{escape(href)}" title="{escape(label)}" aria-label="{escape(label)}" target="_blank" rel="noopener noreferrer" style="{position}"></a>')
  sheets.append(f'<section class="cv-sheet" aria-label="CV page {number} of {len(manifest["pages"])}"><img src="assets/{escape(file)}?v={asset_revision(file)}" width="612" height="792" alt="" aria-hidden="true" loading="lazy"><div class="visually-hidden">{escape(page["text"])}</div>{"".join(links)}</section>')
 return f'''<div class="cv-content">
<div class="cv-toolbar"><a href="assets/cv.pdf?v={asset_revision('cv.pdf')}" target="_blank" rel="noopener" download="Nhat_Minh_Doan_CV.pdf">Download PDF</a></div>
{''.join(sheets)}</div>'''

def redirect_section(section, label):
 target=f'../#{section}'
 # Keep a paper deep link or tracking query from existing bookmarks.
 fragment="(/^#(?:paper|related)-/.test(location.hash) ? location.hash : '#papers')" if section=='papers' else json.dumps('#'+section)
 return f'''<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{label} — Nhat Minh Doan</title><link rel="canonical" href="{BASE}">
<script>location.replace('../' + location.search + {fragment});</script>
<noscript><meta http-equiv="refresh" content="0;url={target}"></noscript>
</head><body><a href="{target}">Open {label} on Bio</a></body></html>'''

def main():
 papers=json.loads((DOCS/'papers.json').read_text())
 content=f'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Nhat Minh Doan (Đoàn Nhật Minh)</title>
<meta name="description" content="Nhat Minh Doan, researcher at the Institute of Mathematics, VAST. Hyperbolic surfaces, length spectra, publications, and contact information.">
<link rel="canonical" href="{BASE}"><link rel="icon" href="assets/favicon.svg" type="image/svg+xml">
<meta property="og:title" content="Nhat Minh Doan (Đoàn Nhật Minh)"><meta property="og:type" content="website"><meta property="og:url" content="{BASE}"><meta property="og:image" content="{BASE}assets/portrait.png">
<link rel="stylesheet" href="assets/site.css?v={asset_revision('site.css')}">
<link rel="stylesheet" href="assets/papers.css?v={asset_revision('papers.css')}">
<noscript><style>.home-actions,.featured-action[data-related-papers]{{display:none}}:is(#papers,#cv,#where-we-may-have-met):not([open]){{display:block}}:is(#papers,#cv,#where-we-may-have-met)>summary{{display:list-item}}</style></noscript>
<script>if(window.self!==window.top)location.replace('embed.html'+location.search+location.hash);</script>
<script defer src="assets/site.js?v={asset_revision('site.js')}" data-catalogue="papers.json"></script>
<script defer src="assets/papers.js?v={asset_revision('papers.js')}"></script>
</head>
<body class="home-page">
{header()}
<main id="main" tabindex="-1">
 <div class="intro content-width">
  <section class="home-intro" aria-labelledby="home-title">
   <h1 id="home-title" class="visually-hidden">Nhat Minh Doan</h1>
   <p class="intro-copy">I’m Minh, a researcher at the Institute of Mathematics, VAST. I study hyperbolic surfaces and their length spectra.</p>
   <figure class="intro-illustration"><img src="assets/surfaces-banner.png?v={asset_revision("surfaces-banner.png")}" width="2046" height="652" alt="Illustrations of surfaces, curves, and decompositions"></figure>
   <p class="intro-question">In the universe of surfaces, curves are the citizens. How does a surface’s geometry determine the lengths of its curves, and what can those lengths reveal about the surface?</p>
  </section>
  <details class="bio-section" name="bio-section" id="academic-background">
   <summary>Academic background and links</summary>
   <figure style="margin:12px 0 16px">
    <img src="assets/minh-academic-path.webp?v={asset_revision('minh-academic-path.webp')}" width="1620" height="1148" alt="Illustrated academic timeline from Ho Chi Minh City through Nice and Luxembourg to VAST, with a Singapore fellowship branching off the ongoing VAST appointment. A hyperbolic triangle says it is missing some degrees." style="display:block;width:100%;height:auto" loading="lazy" decoding="async">
   </figure>
   <ul class="background-list">
    <li>Researcher (2022–present) at the {external('https://math.ac.vn/en','Institute of Mathematics, VAST')}.</li>
    <li>{external('https://snas.org.sg/saseaffellows','SASEA Research Fellow')} (2024–2026) at the {external('https://www.math.nus.edu.sg/','National University of Singapore')}, where I worked with {external('https://sites.google.com/view/serpeowtan/home','Ser Peow Tan')}.</li>
    <li>PhD (2018–2022) at the {external('https://www.uni.lu/fstm-en/research-departments/department-of-mathematics/','University of Luxembourg')}, where {external('https://homeweb.unifr.ch/parlierh/pub/index.html','Hugo Parlier')} supervised my {external('https://orbilu.uni.lu/handle/10993/50710','thesis')}.</li>
    <li>Master’s (2016–2017) at the {external('https://en.wikipedia.org/wiki/Universit%C3%A9_Nice-Sophia-Antipolis','University of Nice Sophia Antipolis')}, supervised by {external('https://flab.perso.math.cnrs.fr/','François Labourie')}.</li>
    <li>BA in Mathematics (2013–2015) at the University of Education, Ho Chi Minh City, Vietnam.</li>
   </ul>
  </details>
  <div class="home-actions">
   <button class="home-primary" id="questions-toggle" type="button" aria-expanded="false" aria-controls="selected-questions" aria-label="Selected questions"><span class="action-label action-label-full">Selected questions</span><span class="action-label action-label-short" aria-hidden="true">Questions</span></button>
   <button class="home-primary" id="browse-papers" type="button" aria-expanded="true" aria-controls="papers" aria-label="Browse all papers"><span class="action-label action-label-full">Browse all papers</span><span class="action-label action-label-short" aria-hidden="true">Papers</span></button>
   <button class="home-primary" id="cv-toggle" type="button" aria-expanded="false" aria-controls="cv" data-bio-panel aria-label="CV"><span class="action-label">CV</span></button>
   <button class="home-primary" id="meetings-toggle" type="button" aria-expanded="false" aria-controls="where-we-may-have-met" data-bio-panel aria-label="Where we may have met"><span class="action-label action-label-full">Where we may have met</span><span class="action-label action-label-short" aria-hidden="true">Meetings</span></button>
  </div>
  {featured_papers(papers)}
  <details class="bio-section" name="bio-section" id="papers" tabindex="-1" aria-label="Browse all papers" open>
   <summary>Browse all papers</summary>
   {papers_panel(papers)}
  </details>
  <details class="bio-section" name="bio-section" id="cv">
   <summary>CV</summary>
   {cv_panel(papers)}
  </details>
  <details class="bio-section" name="bio-section" id="where-we-may-have-met">
   <summary>Where we may have met</summary>
{meetings_panel()}
  </details>
  <script>
   const bioSections = document.querySelectorAll('details[name="bio-section"]');
   const bioButtons = new Map(Array.from(document.querySelectorAll('[data-bio-panel]'), button => [
    document.getElementById(button.getAttribute('aria-controls')), button
   ]));
   for (const [section, button] of bioButtons) {{
    const sync = () => button.setAttribute('aria-expanded', String(section.open));
    button.addEventListener('click', () => {{
     const opening = !section.open;
     if (opening) closeOtherBioSections(section);
     section.open = opening;
     sync();
    }});
    section.addEventListener('toggle', sync);
    sync();
   }}
   function closeOtherBioSections(activeSection) {{
    for (const section of bioSections) {{
     if (section !== activeSection && section.open) {{
      section.open = false;
      bioButtons.get(section)?.setAttribute('aria-expanded', 'false');
     }}
    }}
   }}
   // Older browsers support details but ignore the name attribute.
   for (const section of bioSections) {{
    section.addEventListener('toggle', () => {{
     if (section.open) closeOtherBioSections(section);
    }});
   }}
   function openBioSectionFromHash() {{
    const section = document.getElementById(location.hash.slice(1));
    if (!section?.matches('details.bio-section') || section.id === 'papers') return;
    closeOtherBioSections(section);
    section.open = true;
    bioButtons.get(section)?.setAttribute('aria-expanded', 'true');
    requestAnimationFrame(() => {{
     if (!section.open) return;
     (bioButtons.get(section) || section.querySelector('summary')).focus({{preventScroll: true}});
     section.scrollIntoView({{block: 'start'}});
    }});
   }}
   openBioSectionFromHash();
   window.addEventListener('hashchange', openBioSectionFromHash);
  </script>
 </div>
</main>
</body>
</html>
'''
 (DOCS/'index.html').write_text(content,encoding='utf-8')
 (DOCS/'embed.html').write_text(papers_embed(papers),encoding='utf-8')
 (DOCS/'citations.html').write_text(citation_archive(papers),encoding='utf-8')
 for section,label in [('papers','List of papers'),('cv','CV')]:
  directory=DOCS/section
  directory.mkdir(exist_ok=True)
  (directory/'index.html').write_text(redirect_section(section,label),encoding='utf-8')
 # Existing seminar bookmarks continue to reach the seminar's own website.
 (DOCS/'seminars').mkdir(exist_ok=True)
 (DOCS/'seminars/index.html').write_text("<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<title>Online seminars — Nhat Minh Doan</title>\n<link rel=\"canonical\" href=\"https://sites.google.com/view/nhatminhdoan\">\n<meta http-equiv=\"refresh\" content=\"0;url=https://sites.google.com/view/nhatminhdoan\">\n</head><body><a href=\"https://sites.google.com/view/nhatminhdoan\">Hyperbolic Geometry &amp; Related Topics Online Seminar</a></body></html>\n",encoding='utf-8')
 (DOCS/'homepage/index.html').write_text(f'''<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>Nhat Minh Doan</title>
<link rel="canonical" href="{BASE}">
<script>location.replace('../' + location.search + location.hash);</script>
<noscript><meta http-equiv="refresh" content="0;url=../"></noscript>
</head><body><a href="../">Bio</a></body></html>''',encoding='utf-8')
 for page_path in DOCS.rglob('*.html'):
  if LEGACY in page_path.parents or page_path==DOCS/'statistics-browser.html':continue
  original=page_path.read_text(encoding='utf-8')
  page=original
  reading_page=page_path.name.startswith('markoff-') or page_path.parent==DOCS/'o'
  if reading_page:
   if 'assets/site.css' not in page:
    page=page.replace('</head>',f'<link rel="stylesheet" href="/assets/site.css?v={asset_revision("site.css")}">\n</head>',1)
   if '<main' not in page:
    page=page.replace('<body>','<body><main>',1).replace('</body>','</main></body>',1)
   if 'class="site-header"' not in page:
    page=page.replace('<body>','<body>\n'+header(),1)
   page=re.sub(r'<main(?:\s[^>]*)?>','<main id="main" class="reading-page">',page,count=1)
  if 'assets/site.css' in page:
   page=re.sub(r'\n?<(?:link|script)\b[^>]*data-site-theme[^>]*>(?:</script>)?', '', page)
   theme_assets=(f'<link data-site-theme rel="stylesheet" href="/assets/theme.css?v={asset_revision("theme.css")}">\n'
                 f'<script data-site-theme src="/assets/theme.js?v={asset_revision("theme.js")}"></script>\n')
   page=page.replace('</head>',theme_assets+'</head>',1)
  page=re.sub(r'(?<=src=")((?:\.\./)?assets/site\.js)(?:\?[^" ]*)?',lambda match:match[1]+'?v='+asset_revision('site.js'),page)
  tagged=add_google_tag(page)
  if tagged!=original:page_path.write_text(tagged,encoding='utf-8')
 build_legacy_paths()
 print('Built Bio and the old section redirects')

if __name__=='__main__':main()



