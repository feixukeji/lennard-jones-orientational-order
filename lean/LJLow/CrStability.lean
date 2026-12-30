import LJLow.CrPlateau

/-! # A uniform neighbourhood for each active pattern -/

open Set
namespace LJ.Low
open LJ LowStatement
open LJ.Local (eu cross)

variable {N R : ℕ} {S : Finset Site} {ℓ τ : ℝ} {θ₀ θ₁ : ℝ → ℝ}
  {x y : Fin N → Plane}

/-- The additional margin supplied by the two cutoff factors. -/
structure ActivePattern (ℓ τ : ℝ) (R : ℕ) {S : Finset Site} {N : ℕ}
    (x : Fin N → Plane) (i : Fin N) (L : Site → Tag S N) : Prop where
  base : IsPattern ℓ τ R (frozenConf ℓ S x) (x i) (atTag ℓ x ∘ L)
  center : L 0 = Sum.inl i
  edge : ∀ v ∈ patSet R, ∀ k, v + eu k ∈ patSet R →
    |‖atTag ℓ x (L (v + eu k)) - atTag ℓ x (L v)‖ ^ 2 - ℓ ^ 2| ≤ 3 / 2 * τ * ℓ ^ 2
  sep : ∀ v ∈ patSet R, ∀ j, j ≠ L v → 0.85 * ℓ ≤ ‖atTag ℓ x j - atTag ℓ x (L v)‖

private lemma edge_margin (hℓ : 0 < ℓ) (ht : 0 < τ) (hθ : Cutoffs θ₀ θ₁)
    {Y : Set Plane} {Φ : Site → Plane} (hc : patCut θ₀ θ₁ ℓ τ R Y Φ ≠ 0)
    (v : Site) (hv : v ∈ patSet R) (k : Fin 6) (hk : v + eu k ∈ patSet R) :
    |‖Φ (v + eu k) - Φ v‖ ^ 2 - ℓ ^ 2| ≤ 3 / 2 * τ * ℓ ^ 2 := by
  have key : ∀ w ∈ patSet R, ∀ j ∈ ({0,1,2} : Finset (Fin 6)), w + eu j ∈ patSet R →
      |‖Φ (w + eu j) - Φ w‖ ^ 2 - ℓ ^ 2| ≤ 3 / 2 * τ * ℓ ^ 2 := by
    intro w hw j hj he
    have h1 := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hc).1 w hw) j hj
    rw [ite_eq_left he] at h1
    have h2 := (lt_of_not_ge (mt (hθ.zero₀ _) h1)).le
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ℓ)
    rw [← abs_of_pos (show 0 < ℓ ^ 2 by positivity), ← abs_mul,
      abs_of_pos (show 0 < ℓ ^ 2 by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at h3
    exact h3
  by_cases hj : k ∈ ({0,1,2} : Finset (Fin 6))
  · exact key _ hv _ hj hk
  have h3 : k + 3 ∈ ({0,1,2} : Finset (Fin 6)) := by clear hk; revert hj; revert k; decide
  have hh : eu (k + 3) = -eu k := by exact (show ∀ a : Fin 6, eu (a + 3) = -eu a by decide) k
  have he : v + eu k + eu (k+3) = v := by rw [hh, add_neg_cancel_right]
  have := key _ hk _ h3 (he.symm ▸ hv)
  rwa [he, norm_sub_rev] at this

lemma finite_frozenConf (hℓ : 0 < ℓ) (S : Finset Site) (x : Fin N → Plane) (z : Plane) (r : ℝ) :
    (frozenConf ℓ S x ∩ {w | ‖w - z‖ ≤ r}).Finite := by
  refine ((finite_tags (S := S) hℓ x z r).image (atTag ℓ x)).subset ?_
  rintro w ⟨hw, hd⟩
  rw [← tag_range] at hw
  obtain ⟨j,rfl⟩ := hw
  exact ⟨j, hd, rfl⟩

lemma cutoff_margin (hℓ : 0 < ℓ) (hθ : Cutoffs θ₀ θ₁) {Φ : Site → Plane}
    (hc : patCut θ₀ θ₁ ℓ τ R (frozenConf ℓ S x) Φ ≠ 0)
    (v : Site) (hv : v ∈ patSet R) (z : Plane) (hz : z ∈ frozenConf ℓ S x) (hne : z ≠ Φ v) :
    0.85 * ℓ ≤ ‖z - Φ v‖ := by
  have hp := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hc).2 v hv
  let D := frozenConf ℓ S x \ {Φ v}
  let f := fun y => θ₁ (‖y - Φ v‖ / ℓ)
  have hs : (D ∩ Function.mulSupport f).Finite := by
    refine (finite_frozenConf hℓ S x (Φ v) ℓ).subset ?_
    rintro y ⟨hy, hh⟩
    refine ⟨hy.1, ?_⟩
    change ‖y - Φ v‖ ≤ ℓ
    by_contra! h
    exact hh (hθ.one₁ _ ((le_div_iff₀ hℓ).mpr (by linarith)))
  rw [finprod_mem_eq_prod f hs] at hp
  by_contra! h
  have h0 : f z = 0 := hθ.zero₁ _ ((div_le_iff₀ hℓ).mpr h.le)
  exact hp (Finset.prod_eq_zero (i := z) (hs.mem_toFinset.mpr
    ⟨⟨hz, hne⟩, Function.mem_mulSupport.mpr (h0.trans_ne zero_ne_one)⟩) h0)

lemma active_of_nonzero (hℓ : 0 < ℓ) (ht : 0 < τ) (hθ : Cutoffs θ₀ θ₁)
    (hi : Function.Injective (atTag (S := S) ℓ x)) {i : Fin N}
    {ψ : Plane → ℝ} {B : Finset Site} (h : crField θ₀ θ₁ ψ B ℓ τ R S x i ≠ 0) :
    ∃ L : Site → Tag S N, ActivePattern ℓ τ R x i L := by
  classical
  unfold crField patField at h
  split_ifs at h with hex
  swap
  · simp at h
  let Φ := hex.choose
  have hp : IsPattern ℓ τ R (frozenConf ℓ S x) (x i) Φ := hex.choose_spec
  have hc : patCut θ₀ θ₁ ℓ τ R (frozenConf ℓ S x) Φ ≠ 0 := by
    intro h0
    apply h
    unfold patVal
    rw [show patCut θ₀ θ₁ ℓ τ R (frozenConf ℓ S x) hex.choose = 0 from h0, zero_smul, smul_zero]
  have he : ∀ v ∈ patSet R, ∃ j : Tag S N, atTag ℓ x j = Φ v := fun v hv => by
    have hm := hp.mem _ hv
    rwa [← tag_range] at hm
  let L := fun v => if hv : v ∈ patSet R then (he v hv).choose else Sum.inl i
  have hl : ∀ v ∈ patSet R, atTag ℓ x (L v) = Φ v := by
    intro v hv; unfold L; rw [dite_eq_left hv]; exact (he v hv).choose_spec
  have h0 : L 0 = Sum.inl i := hi (a₂ := .inl i) ((hl _ (zero_mem_patSet R)).trans hp.zero)
  refine ⟨L, ⟨?_, h0, ?_, ?_⟩⟩
  · refine ⟨by rw [Function.comp_apply, h0]; rfl, fun v hv => by rw [Function.comp_apply, hl v hv]; exact hp.mem _ hv, ?_, ?_, ?_, ?_⟩
    · intro v hv w hw heq
      exact hp.inj hv hw ((hl v hv).symm.trans (heq.trans (hl w hw)))
    · intro v hv k hk
      simp only [Function.comp_apply, hl v hv, hl _ hk]
      exact hp.near v hv k hk
    · intro v hv k hk hk'
      simp only [Function.comp_apply, hl v hv, hl _ hk, hl _ hk']
      exact hp.orient v hv k hk hk'
    · intro v hv
      rw [Function.comp_apply, hl v hv]; exact hp.sep _ hv
  · intro v hv k hk
    rw [hl v hv, hl _ hk]
    exact edge_margin hℓ ht hθ hc _ hv _ hk
  · intro v hv j hj
    rw [hl v hv]
    exact cutoff_margin hℓ hθ hc _ hv _ (by rw [← tag_range]; exact ⟨j, rfl⟩)
      (fun heq => hj (hi (heq.trans (hl v hv).symm)))

end LJ.Low
