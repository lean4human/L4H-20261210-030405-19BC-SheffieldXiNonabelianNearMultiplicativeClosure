import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-- The multiplicative extension of Sheffield–Xi Lemma 1 to all finite groups. -/
def wishpool_target_prop : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (G : Type) (_ : Finite G) (instG : Group G),
      letI : Group G := instG
      ∀ (S : Set G), S.Nonempty →
        ∀ ε : ℝ, 0 < ε →
          (Nat.card {p : G × G // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 * p.2 ∈ S} : ℝ) ≥
            (1 - ε) * (Nat.card S : ℝ) ^ 2 →
          ∃ H : Subgroup G,
            (Nat.card H : ℝ) ≤ (1 + K * ε) * (Nat.card S : ℝ) ∧
            (Nat.card ↥((H : Set G) ∩ S) : ℝ) ≥ (1 - K * ε) * (Nat.card S : ℝ)
