import json, math, os, re, statistics, subprocess
from pathlib import Path
fixture, = Path('fixtures').glob('01972*.fz')
expected = fixture.with_suffix('.expected.txt').read_bytes()
arms = {'base':'/tmp/fz61-release-base','pr':'/tmp/fz61-release-single'}
def measure(arm):
    result = subprocess.run(['/usr/bin/time','-l',arms[arm],'interp',str(fixture)],env={**os.environ,'FZ_P61':'merge'},input=b'',capture_output=True,check=True)
    assert result.stdout == expected, arm
    lines = result.stderr.decode()
    return {label: int(re.search(r'^\s*(\d+)\s+'+label+'$',lines,re.M)[1]) for label in ['cycles elapsed','instructions retired']}
for arm in arms: measure(arm)
pairs = []
for r in range(12):
    pairs.append({a:measure(a) for a in (list(arms) if r%2==0 else list(reversed(arms)))})
Path('/tmp/fz1250-cycles.json').write_text(json.dumps(pairs,indent=2)+'\n')
for metric in pairs[0]['pr']:
    med = [statistics.median(p[a][metric] for p in pairs) for a in arms]
    n = sum(p['pr'][metric]!=p['base'][metric] for p in pairs)
    wins = sum(p['pr'][metric]<p['base'][metric] for p in pairs)
    prob=min(1,2*sum(math.comb(n,i) for i in range(min(wins,n-wins)+1))/2**n)
    print(metric,med,med[1]/med[0]-1,wins,n,prob)
