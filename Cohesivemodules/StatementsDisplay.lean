import Cohesivemodules.Statements
import Cohesivemodules.StatementsConditional
import Cohesivemodules.StatementsTwisted

set_option linter.style.header false

/-!
# The three main statements, written out

doc-gen4 does not render the defining equation of a `def` longer than 200 characters
(`DocGen4.Process.equationLimit`), so the API pages of the frozen statements
`Cohesive.MainStatement`, `Cohesive.MainStatementConditional` and `Cohesive.MainStatementTwisted`
show only `: Prop`. This file restates each of them as an `↔` whose right-hand side is the body
of the frozen definition, proved by `Iff.rfl`; theorem signatures are always rendered in full.
The proof `Iff.rfl` checks that each right-hand side is literally the frozen statement. Nothing
here is used by any other file.
-/

namespace Cohesive

open CategoryTheory Manifold
open scoped ContDiff

/-- **The main statement, written out** (Z5.j; documentation only). `Cohesive.MainStatement`
holds if and only if, for every finite-dimensional complex normed space `E` and every compact
Hausdorff complex manifold `X` modelled on `E`, Block's functor
`blockFunctor E X : Ho(P_{𝒜_X(X)}) ⥤ D(O_X-Mod)` is full and faithful with essential image the
perfect complexes. The right-hand side is the body of the frozen definition, by `Iff.rfl`; see
its docstring for the source and deviations. -/
theorem mainStatement_iff : MainStatement ↔
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X],
        letI := HasDerivedCategory.standard (Mod (ringOf (holSheaf E X)))
        (blockFunctor E X).Full ∧ (blockFunctor E X).Faithful ∧
          (blockFunctor E X).essImage = Perf (ringOf (holSheaf E X)) :=
  Iff.rfl

/-- **The main statement, conditional, written out** (blueprint §1, M; documentation only).
`Cohesive.MainStatementConditional` is `Cohesive.MainStatement` with the hypotheses
`DolbeaultGrothendieck E X` and `LocalGaugeLemma E X`. The right-hand side is the body of the
frozen definition, by `Iff.rfl`; see its docstring for the source and deviations. -/
theorem mainStatementConditional_iff : MainStatementConditional ↔
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X],
      DolbeaultGrothendieck E X → LocalGaugeLemma E X →
        letI := HasDerivedCategory.standard (Mod (ringOf (holSheaf E X)))
        (blockFunctor E X).Full ∧ (blockFunctor E X).Faithful ∧
          (blockFunctor E X).essImage = Perf (ringOf (holSheaf E X)) :=
  Iff.rfl

/-- **The twisted main statement, written out** (Z3.v; documentation only).
`Cohesive.MainStatementTwisted` holds if and only if, for every compact Hausdorff complex
manifold `X`, every `∂̄`-closed `h ∈ 𝒜^{0,2}(X)` and every twist datum `T` for `h`, the functor
`twistedBlockFunctor h T : Ho(P_{(𝒜_X(X), ∂̄, h)}) ⥤ D(TwMod O_X U ȟ)` is full and faithful with
essential image the twisted perfect complexes `TwPerf`. The right-hand side is the body of the
frozen definition, by `Iff.rfl`; see its docstring for the source and deviations (⚠ stated for
every twist datum; `O_X` spelled `(dolbeaultPreData E X).toSheafData.O`). -/
theorem mainStatementTwisted_iff : MainStatementTwisted ↔
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] (h : DolbeaultClosed2 E X)
      (T : TwistData E X h),
        letI := HasDerivedCategory.standard
          (TwMod (dolbeaultPreData E X).toSheafData.O T.U T.ch)
        (twistedBlockFunctor h T).Full ∧ (twistedBlockFunctor h T).Faithful ∧
          (twistedBlockFunctor h T).essImage =
            TwPerf (dolbeaultPreData E X).toSheafData.O T.U T.ch :=
  Iff.rfl

end Cohesive
