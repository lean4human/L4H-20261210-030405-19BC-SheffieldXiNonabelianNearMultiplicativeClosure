import Target
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic

private def leftTranslate {G : Type*} [Group G] (g : G) (S : Finset G) : Finset G :=
  S.map (Equiv.mulLeft g).toEmbedding

private theorem mem_leftTranslate {G : Type*} [Group G] {g x : G} {S : Finset G} :
    x ∈ leftTranslate g S ↔ g⁻¹ * x ∈ S := by
  rw [leftTranslate, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, heq⟩
    change g * a = x at heq
    simpa [← heq, ← mul_assoc] using ha
  · intro h
    exact ⟨g⁻¹ * x, h, by change g * (g⁻¹ * x) = x; simp [← mul_assoc]⟩

private theorem translate_card {G : Type*} [Group G] (g : G) (S : Finset G) :
    (leftTranslate g S).card = S.card := Finset.card_map _

private def defect {G : Type*} [DecidableEq G] [Group G] (S : Finset G) (g : G) : ℕ :=
  (S \ leftTranslate g S).card

private theorem overlap_add_defect {G : Type*} [DecidableEq G] [Group G]
    (S : Finset G) (g : G) :
    (S ∩ leftTranslate g S).card + defect S g = S.card := by
  exact Finset.card_inter_add_card_sdiff _ _

private theorem defect_one {G : Type*} [DecidableEq G] [Group G] (S : Finset G) :
    defect S 1 = 0 := by
  have h : leftTranslate 1 S = S := by ext x; simp [mem_leftTranslate]
  simp [defect, h]

private theorem defect_inv {G : Type*} [DecidableEq G] [Group G] (S : Finset G) (g : G) :
    defect S g⁻¹ = defect S g := by
  have h : leftTranslate g (S ∩ leftTranslate g⁻¹ S) = S ∩ leftTranslate g S := by
    ext x
    simp [mem_leftTranslate, Finset.mem_inter, ← mul_assoc, and_comm]
  have eq := congrArg Finset.card h
  rw [translate_card] at eq
  have := overlap_add_defect S g
  have := overlap_add_defect S g⁻¹
  omega

private theorem defect_mul_le {G : Type*} [DecidableEq G] [Group G] (S : Finset G) (g h : G) :
    defect S (g * h) ≤ defect S g + defect S h := by
  have hsub : S \ leftTranslate (g * h) S ⊆
      (S \ leftTranslate g S) ∪ leftTranslate g (S \ leftTranslate h S) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_leftTranslate, mul_inv_rev,
      mul_assoc] at hx ⊢
    by_cases hh : g⁻¹ * x ∈ S
    · exact Or.inr ⟨hh, hx.2⟩
    · exact Or.inl ⟨hx.1, hh⟩
  unfold defect
  exact (Finset.card_le_card hsub).trans <| by
    simpa only [translate_card] using Finset.card_union_le
      (S \ leftTranslate g S) (leftTranslate g (S \ leftTranslate h S))

open scoped BigOperators

private theorem overlap_has_good_pair {G : Type*} [DecidableEq G] [Group G]
    (S B : Finset G) (g : G)
    (h : 2 * B.card < (S ∩ leftTranslate g S).card) :
    ∃ x ∈ S, x ∉ B ∧ g⁻¹ * x ∈ S ∧ g⁻¹ * x ∉ B := by
  by_contra! hf
  have hsub : S ∩ leftTranslate g S ⊆ B ∪ leftTranslate g B := by
    intro x hx
    have hmem := Finset.mem_inter.mp hx
    rw [mem_leftTranslate] at hmem
    rw [Finset.mem_union, mem_leftTranslate]
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · exact Or.inr (hf x hmem.1 hb hmem.2)
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le B (leftTranslate g B))
  rw [translate_card] at hu
  omega

private theorem large_overlap_small_defect {G : Type*} [DecidableEq G] [Group G]
    (S : Finset G) (hS : S.Nonempty) (ε : ℝ) (hε : 0 < ε)
    (havg : (∑ x ∈ S, (defect S x : ℝ)) ≤ ε * (S.card : ℝ) ^ 2)
    (g : G) (hg : (defect S g : ℝ) < (S.card : ℝ) / 2) :
    (defect S g : ℝ) ≤ 8 * ε * S.card := by
  classical
  let C : ℝ := 4 * ε * S.card
  let B := S.filter fun x => C < (defect S x : ℝ)
  have hB : B ⊆ S := Finset.filter_subset _ _
  have hC : 0 < C := by
    have hcard : 0 < S.card := Finset.card_pos.mpr hS
    dsimp [C]
    positivity
  have hconst : C * B.card ≤ ε * (S.card : ℝ) ^ 2 := by
    calc
      _ = ∑ _x ∈ B, C := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, (defect S x : ℝ) := by
        exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
      _ ≤ ∑ x ∈ S, (defect S x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => by positivity)
      _ ≤ _ := havg
  have hBcard : 4 * (B.card : ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_left ?_ (show 0 < ε * S.card by dsimp [C] at hC; positivity)
    dsimp [C] at hconst
    nlinarith
  have hov := overlap_add_defect S g
  have hov' : ((S ∩ leftTranslate g S).card : ℝ) + (defect S g : ℝ) = S.card := by
    exact_mod_cast hov
  have hgood : 2 * B.card < (S ∩ leftTranslate g S).card := by
    exact_mod_cast (show 2 * (B.card : ℝ) < (S ∩ leftTranslate g S).card by linarith)
  obtain ⟨x, hx, hxB, hy, hyB⟩ := overlap_has_good_pair S B g hgood
  have hbound (y : G) (hy : y ∈ S) (hyB : y ∉ B) : (defect S y : ℝ) ≤ C := by
    by_contra! hh
    exact hyB (Finset.mem_filter.mpr ⟨hy, hh⟩)
  have hm : g = x * (g⁻¹ * x)⁻¹ := by simp [mul_inv_rev, ← mul_assoc]
  have hprod := defect_mul_le S x (g⁻¹ * x)⁻¹
  rw [← hm, defect_inv] at hprod
  have hh : (defect S g : ℝ) ≤ (defect S x : ℝ) + (defect S (g⁻¹ * x) : ℝ) := by
    exact_mod_cast hprod
  dsimp [C] at *
  linarith [hbound x hx hxB, hbound (g⁻¹ * x) hy hyB]

private theorem sum_overlap_card {G : Type*} [DecidableEq G] [Group G]
    (S T : Finset G) :
    Fintype.card (Σ g : T, ↥(S ∩ leftTranslate (g : G) S)) =
      ∑ g ∈ T, (S ∩ leftTranslate g S).card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, Finset.univ_eq_attach]
  exact Finset.sum_attach T (fun g => (S ∩ leftTranslate g S).card)

private theorem good_pair_card {G : Type*} [DecidableEq G] [Group G] (S : Finset G) :
    Nat.card {p : G × G // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 * p.2 ∈ S} =
      ∑ g ∈ S, (S ∩ leftTranslate g S).card := by
  let e : {p : G × G // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 * p.2 ∈ S} ≃
      Σ g : S, ↥(S ∩ leftTranslate (g : G) S) :=
    { toFun := fun ⟨⟨g, x⟩, hg, hx, hxg⟩ => ⟨⟨g, hg⟩, ⟨g * x, by
        rw [Finset.mem_inter, mem_leftTranslate]
        exact ⟨hxg, by simpa [← mul_assoc] using hx⟩⟩⟩
      invFun := fun ⟨⟨g, hg⟩, ⟨y, hy⟩⟩ => ⟨(g, g⁻¹ * y), by
        rw [Finset.mem_inter, mem_leftTranslate] at hy
        exact ⟨hg, hy.2, by simpa [← mul_assoc] using hy.1⟩⟩
      left_inv := by
        rintro ⟨⟨g, x⟩, _⟩
        apply Subtype.ext
        simp [← mul_assoc]
      right_inv := by
        rintro ⟨⟨g, _⟩, ⟨y, _⟩⟩
        simp [← mul_assoc] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, sum_overlap_card]

private theorem sum_overlap_le_square {G : Type*} [DecidableEq G] [Group G]
    (S T : Finset G) : (∑ g ∈ T, (S ∩ leftTranslate g S).card) ≤ S.card ^ 2 := by
  let f : (Σ g : T, ↥(S ∩ leftTranslate (g : G) S)) → S × S :=
    fun ⟨g, y⟩ => ⟨⟨y.val, (Finset.mem_inter.mp y.property).1⟩,
      ⟨g.val⁻¹ * y.val, mem_leftTranslate.mp ((Finset.mem_inter.mp y.property).2)⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨g, hg⟩, ⟨y, hy⟩⟩ ⟨⟨h, hh⟩, ⟨z, hz⟩⟩ e
    have ey : y = z := congrArg (fun p : S × S => p.1.val) e
    subst z
    have e2 : g⁻¹ * y = h⁻¹ * y := congrArg (fun p : S × S => p.2.val) e
    have eh : g = h := inv_injective (mul_right_cancel e2)
    subst h
    rfl
  have hc := Fintype.card_le_of_injective f hf
  rw [sum_overlap_card, Fintype.card_prod, Fintype.card_coe] at hc
  simpa only [pow_two] using hc

private theorem stability_small {G : Type*} [Fintype G] [DecidableEq G] [Group G]
    (S : Finset G) (hne : S.Nonempty) (ε : ℝ) (hε : 0 < ε) (ht : ε < 1 / 64)
    (havg : (∑ x ∈ S, (defect S x : ℝ)) ≤ ε * (S.card : ℝ) ^ 2) :
    (by classical exact ∃ H : Subgroup G,
      ((Finset.univ.filter fun x => x ∈ H).card : ℝ) ≤ (1 + 64 * ε) * S.card ∧
      ((S.filter fun x => x ∈ H).card : ℝ) ≥ (1 - 64 * ε) * S.card) := by
  classical
  let N : ℝ := S.card
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Finset.card_pos.mpr hne
  have hstep (g : G) (hg : (defect S g : ℝ) < N / 2) :
      (defect S g : ℝ) ≤ 8 * ε * N :=
    large_overlap_small_defect S hne ε hε havg g hg
  let H : Subgroup G :=
    { carrier := {g | (defect S g : ℝ) < N / 2}
      one_mem' := by simp [defect_one, hN]
      inv_mem' := by
        intro g h
        simpa only [Set.mem_ofPred_eq, defect_inv] using h
      mul_mem' := by
        intro g h hg hh
        change (defect S (g * h) : ℝ) < N / 2
        have hmul : (defect S (g * h) : ℝ) ≤ (defect S g : ℝ) + (defect S h : ℝ) := by
          exact_mod_cast defect_mul_le S g h
        have hex : 16 * ε * N < N / 2 := by
          nlinarith [mul_lt_mul_of_pos_right ht hN]
        linarith [hstep g hg, hstep h hh] }
  refine ⟨H, ?_, ?_⟩
  · let T := Finset.univ.filter fun g => g ∈ H
    have hrow (g : G) (hg : g ∈ T) :
        (1 - 8 * ε) * N ≤ ((S ∩ leftTranslate g S).card : ℝ) := by
      have hg' : g ∈ H := (Finset.mem_filter.1 hg).2
      have hoff : ((S ∩ leftTranslate g S).card : ℝ) + (defect S g : ℝ) = N := by
        dsimp [N]
        exact_mod_cast overlap_add_defect S g
      linarith [hstep g hg']
    have hcount : (∑ g ∈ T, ((S ∩ leftTranslate g S).card : ℝ)) ≤ N ^ 2 := by
      dsimp [N]
      exact_mod_cast sum_overlap_le_square S T
    have hb : (T.card : ℝ) * ((1 - 8 * ε) * N) ≤ N ^ 2 := by
      calc
        _ = ∑ _g ∈ T, (1 - 8 * ε) * N := by simp
        _ ≤ _ := Finset.sum_le_sum hrow
        _ ≤ _ := hcount
    have hfactor : 0 < 1 - 8 * ε := by linarith
    have hsize : (T.card : ℝ) * (1 - 8 * ε) ≤ N := by
      apply le_of_mul_le_mul_right ?_ hN
      nlinarith only [hb]
    have hcompat : 1 ≤ (1 + 64 * ε) * (1 - 8 * ε) := by
      nlinarith [mul_le_mul_of_nonneg_left ht.le hε.le]
    apply le_of_mul_le_mul_right ?_ hfactor
    exact hsize.trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hcompat hN.le])
  · let B := S.filter fun g => g ∉ H
    have hs : (B.card : ℝ) * (N / 2) ≤ ε * N ^ 2 := by
      calc
        _ = ∑ _g ∈ B, N / 2 := by simp
        _ ≤ ∑ g ∈ B, (defect S g : ℝ) := by
          apply Finset.sum_le_sum
          intro g hg
          have hg' : g ∉ H := (Finset.mem_filter.1 hg).2
          exact le_of_not_gt hg'
        _ ≤ ∑ g ∈ S, (defect S g : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
        _ ≤ _ := havg
    have hbad : (B.card : ℝ) ≤ 2 * ε * N := by
      apply le_of_mul_le_mul_right ?_ hN
      nlinarith only [hs]
    have hpartition : ((S.filter fun x => x ∈ H).card : ℝ) + (B.card : ℝ) = N := by
      dsimp [N, B]
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ H)
    change (1 - 64 * ε) * N ≤ _
    nlinarith [mul_nonneg hε.le hN.le]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨64, by norm_num, ?_⟩
  intro G _ instG
  letI : Group G := instG
  letI : Fintype G := Fintype.ofFinite G
  classical
  intro S hS ε hε hgood
  let s := S.toFinset
  have hcoe : (↑s : Set G) = S := Set.coe_toFinset S
  have hmem (x : G) : x ∈ s ↔ x ∈ S := Set.mem_toFinset
  have hne : s.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, (hmem x).2 hx⟩
  have hcard : Nat.card S = s.card := by
    rw [← hcoe, Nat.card_eq_fintype_card]
    simp
  by_cases ht : ε < 1 / 64
  · have hpairs : Nat.card {p : G × G // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 * p.2 ∈ S} =
        ∑ g ∈ s, (s ∩ leftTranslate g s).card := by
      simpa only [hmem] using good_pair_card s
    rw [hpairs, Nat.cast_sum, hcard] at hgood
    have hsum : (∑ x ∈ s, ((s ∩ leftTranslate x s).card : ℝ)) +
        (∑ x ∈ s, (defect s x : ℝ)) = (s.card : ℝ) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have hterm (x : G) : ((s ∩ leftTranslate x s).card : ℝ) + (defect s x : ℝ) =
          s.card := by exact_mod_cast overlap_add_defect s x
      simp_rw [hterm]
      simp [pow_two]
    have havg : (∑ x ∈ s, (defect s x : ℝ)) ≤ ε * (s.card : ℝ) ^ 2 := by
      nlinarith only [hgood, hsum]
    obtain ⟨H, hsize, hinter⟩ := stability_small s hne ε hε ht havg
    have hH : (↑(Finset.univ.filter fun x => x ∈ H) : Set G) = H := by ext x; simp
    have hI : (↑(s.filter fun x => x ∈ H) : Set G) = (H : Set G) ∩ S := by
      ext x
      simp [hmem, and_comm]
    refine ⟨H, ?_, ?_⟩
    · rw [hcard]
      have heq : Nat.card H = (Finset.univ.filter fun x => x ∈ H).card := by
        change Nat.card ↥(H : Set G) = _
        rw [← hH]
        change Nat.card ↥(Finset.univ.filter fun x => x ∈ H) = _
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      simpa only [heq] using hsize
    · rw [hcard, ← hI]
      change (1 - 64 * ε) * (s.card : ℝ) ≤ (Nat.card ↥(s.filter fun x => x ∈ H) : ℝ)
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact hinter
  · refine ⟨⊥, ?_, ?_⟩
    · have hone : (1 : ℝ) ≤ Nat.card S := by
        rw [hcard]
        exact_mod_cast Finset.card_pos.mpr hne
      have hnon : 0 ≤ (Nat.card S : ℝ) := by positivity
      have hbot : Nat.card (⊥ : Subgroup G) = 1 := by simp [Nat.card_eq_fintype_card]
      rw [hbot, Nat.cast_one]
      nlinarith [mul_nonneg hε.le hnon]
    · have hnon : 0 ≤ (Nat.card S : ℝ) := by positivity
      have hzero : (1 - 64 * ε) * (Nat.card S : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hnon
      exact hzero.trans (by positivity)
