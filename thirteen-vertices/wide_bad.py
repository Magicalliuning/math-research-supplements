from obtwide import read
from top_bad import challenge
from pathlib import Path
if __name__=='__main__':
    challenge('wide',Path('obtwide.txt').read_bytes().decode('ascii'),read,lambda s:',' in s)
