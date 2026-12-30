from reverse import *
class ReturnCut(ReturnArc):
    def __init__(self,box,k,turn):
        super().__init__(box,k,turn)
        if self.trans[0][0]!=1:raise ValueError('lift index')
        self.trans[0]=(1,(lifted_ratio(1,box[0][1]),))
def read_cut(f):
    install_lens()
    run(BR,f,False,ReturnCut,start=start_bridge(BR))
if __name__=='__main__':
    op,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:read_cut(f)
