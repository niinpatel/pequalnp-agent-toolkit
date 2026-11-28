#!/usr/bin/env python3
"""watch.py END_HHMM: every 10 minutes, download the desk's public gaps.json and record, per step id,
when it was first seen posted, when it was first seen with an open PR (pr_open > 0), and when it left the
list (checked or withdrawn). State in $PNP_RUN/watch/state.json; a report of steps
posted for more than 2 hours that never had a PR is written to watch/report.txt after each pass."""
import json, os, re, subprocess, sys, time
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN
D = RUN + '/watch'; S = D + '/state.json'; END = sys.argv[1] if len(sys.argv) > 1 else '0330'
st = json.load(open(S)) if os.path.exists(S) else {}
def now(): return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
while True:
    t = now(); tmp = D + '/gaps.tmp'
    r = subprocess.run(['curl', '-sSf', '--proto', '=https', '-m', '90', '-o', tmp, 'https://data.pequalnp.com/data/desk/gaps.json'])
    if r.returncode == 0:
        try:
            d = json.load(open(tmp)); posted = {g['id']: g for g in d['gaps']}
            for i, g in posted.items():
                e = st.setdefault(i, {'first': t, 'title': (g.get('title') or g['statement'][:120])[:160], 'level': g.get('level'), 'kind': g.get('kind')})
                e['last'] = t; e.pop('gone', None)
                if g.get('pr_open') and 'pr' not in e: e['pr'] = t
            for i, e in st.items():
                if i not in posted and 'gone' not in e: e['gone'] = t
            json.dump(st, open(S, 'w'))
            rows = []
            for i, e in st.items():
                if 'gone' in e or 'pr' in e: continue
                age = (time.mktime(time.strptime(t, '%Y-%m-%dT%H:%M:%SZ')) - time.mktime(time.strptime(e['first'], '%Y-%m-%dT%H:%M:%SZ'))) / 3600
                if age >= 2 and not re.match(r'(False:|It is false that)', e['title']): rows.append((age, i, e))
            with open(D + '/report.txt', 'w') as f:
                f.write(f'{t}: {len(posted)} posted; {len(rows)} positive-side steps seen for >= 2 h with no PR ever (ages are lower bounds before the first pass)\n')
                for age, i, e in sorted(rows, key=lambda x: -x[0]): f.write(f'{age:5.1f}h {i} {e.get("level")} {e.get("kind")} | {e["title"]}\n')
        except Exception as ex:
            open(D + '/errors.log', 'a').write(f'{t} {ex}\n')
    if time.strftime('%H%M', time.gmtime()) >= END and time.strftime('%H%M', time.gmtime()) < '1200': break
    time.sleep(600)
