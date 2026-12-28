"""Five arc directions for the joint-angle proof. No search backend needed."""
from joint import *
class Five(Bend):
    def __init__(self,box,K,turn):
        super().__init__(box,K,turn,COREMODES+('one',))
if __name__=='__main__':invoke(Five)
