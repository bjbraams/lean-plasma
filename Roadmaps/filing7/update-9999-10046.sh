#!/usr/bin/env bash
# Update PRs #9999 and #10046: push dlmf and the two branches, update titles and descriptions, post the replies.
#
#   1. Export GITHUB_WRITE_TOKEN, or replace the '...' below by your GitHub write token.
#   2. bash ~/lean-plasma/Roadmaps/filing7/update-9999-10046.sh            (dry run: shows what it would do)
#      bash ~/lean-plasma/Roadmaps/filing7/update-9999-10046.sh --post     (pushes and posts)
#
# Rerunning is safe: a reply that is already on the PR is not posted again. The token is sent only in the
# Authorization header to api.github.com and is never printed.
set -euo pipefail
: "${GITHUB_WRITE_TOKEN:=...}"
export GITHUB_WRITE_TOKEN
[[ $GITHUB_WRITE_TOKEN == ... ]] && { echo "Fill in GITHUB_WRITE_TOKEN in this script first."; exit 1; }
cd /ufs/braams/TauCetiRoadmap
BRANCHES=(transport-theorems-level-sets linearized-collision-operators)
if [[ ${1:-} == --post ]]; then git push origin dlmf "${BRANCHES[@]}"; sleep 10
else echo "(dry run) would run: git push origin dlmf ${BRANCHES[*]}"; fi
python3 -I - "${1:-}" <<'PY'
import json, os, subprocess, sys, urllib.error, urllib.request
API = 'https://api.github.com/repos/TauCetiProject/TauCetiRoadmap'
TOK = os.environ['GITHUB_WRITE_TOKEN']
R = '/ufs/braams/lean-plasma/Roadmaps/'
PRS = [(9999, 'transport-theorems-level-sets', 'TransportTheoremsForMovingDomainsAndLevelSets'),
       (10046, 'linearized-collision-operators', 'LinearizedCollisionOperatorsAndLinearTransport')]
post = sys.argv[1:] == ['--post']
def call(method, url, data=None):
    req = urllib.request.Request(url, method=method, data=None if data is None else json.dumps(data).encode(),
                                 headers={'Authorization': 'Bearer ' + TOK, 'Accept': 'application/vnd.github+json',
                                          'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(req) as r: return json.load(r)
    except urllib.error.HTTPError as e:
        try: msg = json.load(e).get('message')
        except Exception: msg = ''
        sys.exit(f'{method} {url}: HTTP {e.code} {msg}; stopped, rerun is safe')
norm = lambda t: (t or '').replace('\r', '').strip()
for n, branch, name in PRS:
    title, body = open(f'{R}{name}/body.md').read().split('\n', 1)
    reply = open(f'{R}filing7/reply-{n}.md').read()
    pr = call('GET', f'{API}/pulls/{n}')
    local = subprocess.run(['git', 'rev-parse', branch], capture_output=True, text=True).stdout.strip()
    if pr['head']['ref'] != branch: sys.exit(f'#{n} is not the PR of {branch}')
    if post and pr['head']['sha'] != local: sys.exit(f'#{n}: head is not the local {branch} yet; rerun in a minute')
    if norm(pr['title']) == title.strip() and sorted(norm(pr['body']).split('\n')) == sorted(norm(body).split('\n')): print(f'#{n}: title and description are up to date')
    else:
        print(f'#{n}: {"update" if post else "would update"} title and description')
        if post: call('PATCH', f'{API}/pulls/{n}', {'title': title.strip(), 'body': norm(body) + '\n'})
    if any(norm(c['body']) == norm(reply) for c in call('GET', f'{API}/issues/{n}/comments?per_page=100')): print(f'#{n}: reply is already there')
    else:
        print(f'#{n}: {"post" if post else "would post"} the reply ({len(reply)} characters)')
        if post: call('POST', f'{API}/issues/{n}/comments', {'body': norm(reply) + '\n'})
PY
