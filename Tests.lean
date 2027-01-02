import MpstTests.Scoped
import MpstTests.Process
import MpstTests.Frontend
import MpstTests.Projection
import MpstTests.Compilation
import MpstTests.Pipeline

open MpstTests

def main : IO Unit := do
  checkNumericLabels
  checkCalls
  lexSource
  checkDialects
  parseDocument
  lowerSuffix
  lowerDirectedChoices
  checkChoiceRec
  lowerBinders
  projectChoices
  projectRecursion
  checkControlGraph
  checkObservableHeads
  checkHeadFrontiers
  checkFullProjection
  checkScribblePipeline
  checkDeepProjection
  compileRecursiveEndpoint
  checkGraphMerge
  diagnostics
  IO.println "Scribble frontend and MPST projection tests passed"
