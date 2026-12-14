import Mathlib
import OAI.NumberTheory.Transcendence.Exponential.CM.Classify
import OAI.NumberTheory.Transcendence.Exponential.CM.Motion
import OAI.NumberTheory.Transcendence.Exponential.CM.Realize
import OAI.NumberTheory.Transcendence.Exponential.CM.Rectangle
import OAI.NumberTheory.Transcendence.Exponential.CM.System
import OAI.NumberTheory.Transcendence.Exponential.Fields.BetaPeriod
import OAI.NumberTheory.Transcendence.Exponential.Peak.Geometry
import OAI.NumberTheory.Transcendence.Exponential.Peak.PathStep
import OAI.NumberTheory.Transcendence.Exponential.Siegel.RectPeriod
import OAI.NumberTheory.Transcendence.Geo.Theta.Compare
import OAI.NumberTheory.Transcendence.MixedTate.AV.Atiyah
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.MixedTate.AV.NFProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaWeil
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.LogarithmIndependence
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials

/-!
# Common CM and beta-period inputs

These fourteen declarations are taken verbatim from OpenAI, openai/math,
commit 0a7d702ba75db81ba09de7600adeefcd637588c1, under Apache-2.0.
Source: lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialIndependence.lean.
Both proofs import this module to avoid defining these declarations twice.
-/

theorem OAI.NumberTheory.Transcendence.Exponential.CMModel.assembled :
    OAI.NumberTheory.Transcendence.Exponential.CMModel :=
  @OAI.NumberTheory.Transcendence.Exponential.CMModel.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.RealizeType.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic.assembled)
    (@OAI.NumberTheory.Transcendence.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.Transcendence.UVETheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.EP.BetaPeriod.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EP.BetaPeriod :=
  @OAI.NumberTheory.Transcendence.Exponential.EP.BetaPeriod.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.CMModel.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.CMFacts.assembled :
    OAI.NumberTheory.Transcendence.Exponential.CMFacts :=
  @OAI.NumberTheory.Transcendence.Exponential.CMFacts.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.RealizeType.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic.assembled)
    (@OAI.NumberTheory.Transcendence.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.Transcendence.UVETheory.assembled)

theorem OAI.NumberTheory.Transcendence.AGp.PairTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.PairTheory :=
  @OAI.NumberTheory.Transcendence.AGp.PairTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.AtiyahTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Theta.Derivative.assembled :
    OAI.NumberTheory.Transcendence.Theta.Derivative :=
  @OAI.NumberTheory.Transcendence.Theta.Derivative.assemblyStep
    (@OAI.NumberTheory.Transcendence.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.RectPeriod.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.RectPeriod :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.RectPeriod.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.assembled.{0})
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.RectFamily.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.CMRelations.assembled :
    OAI.NumberTheory.Transcendence.Exponential.CMRelations :=
  @OAI.NumberTheory.Transcendence.Exponential.CMRelations.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.Transcendence.UVETheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.PairTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.Transcendence.Theta.Derivative.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.RectPeriod.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.CMFacts.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.PeakGeometry.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PeakGeometry :=
  @OAI.NumberTheory.Transcendence.Exponential.PeakGeometry.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.Transcendence.AGp.DivisionTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.DivisionTheory :=
  @OAI.NumberTheory.Transcendence.AGp.DivisionTheory.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.PeakPath.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PeakPath :=
  @OAI.NumberTheory.Transcendence.Exponential.PeakPath.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.PeakGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.DivisionTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurvePathGeneration.assembled)
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})

theorem OAI.NumberTheory.Transcendence.AGp.NFTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.NFTheory :=
  @OAI.NumberTheory.Transcendence.AGp.NFTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.Transcendence.AGp.WeilTheory.assembled :
    OAI.NumberTheory.Transcendence.AGp.WeilTheory :=
  @OAI.NumberTheory.Transcendence.AGp.WeilTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.AppellTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.assembled)

theorem OAI.NumberTheory.Transcendence.Exponential.GiantMotion.assembled :
    OAI.NumberTheory.Transcendence.Exponential.GiantMotion :=
  @OAI.NumberTheory.Transcendence.Exponential.GiantMotion.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.WeilTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Exponential.GiantObstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.GiantObstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.GiantObstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.Transcendence.UVETheory.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.GeometryTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PeakPath.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PeakGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.AGp.NFTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.GiantMotion.assembled)
