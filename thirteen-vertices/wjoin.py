"""The closed acute and right-angle domain with specified merged rank bounds."""
import topbox as tb
import last as la
from rank_table import parse
import sys
def read(tag,f):
    table=parse(tag)
    if len(table)!=3 or tuple(x[0] for x in table)!=la.LAST:raise ValueError('rank shape')
    la.TRIPLES=tb.TRIPLES=table
    tb.rt.cache_clear()
    tb.START=la.LSTART
    tb.read_top(f)
if __name__=='__main__':
    op,tag,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:read(tag,f)
