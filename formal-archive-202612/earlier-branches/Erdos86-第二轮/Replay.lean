import LeanChecker

#eval do
  replayFromImports `SlopeBound
  IO.println "kernel replay OK: SlopeBound"

#eval do
  replayFromImports `Coercive
  IO.println "kernel replay OK: Coercive"
