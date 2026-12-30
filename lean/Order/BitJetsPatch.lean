import Order.JetOrbit
import Order.StarJets
import Orient.Swap.Loc.Hard
import Orient.Swap.Loc.Embedding

/-! The gate and wall products on a specified finite patch. Recentring
the wall tests avoids any bound on the position of the root in the period. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.BitJet
open Concrete

private lemma scales (w : Window) :
    ∀ᶠ a in table w, a.τ ≤ 1/1000 ∧ a.τ⁻¹ ≤ a.β ∧ a.b⁻¹ ≤ a.β ∧
      a.b ≤ 1 ∧ 20*K₀ a ≤ a.β ∧ a.η⁻¹ ≤ a.β := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun η _ _ _ _ _ _ => ?_
  let K := 30*(1+Gen.spacing w.m w.n)
  filter_upwards [knobs_large (by decide : 7 < 26) 1000,
    knobs_large (by decide : 9 < 26) 1] with f ht hb
  filter_upwards [eventually_ge_atTop ((f 7)⁻¹)⁻¹, eventually_ge_atTop ((f 9)⁻¹)⁻¹,
    eventually_ge_atTop (20*K), eventually_ge_atTop η⁻¹] with β t b k e
  exact fun _ _ => ⟨show (f 7)⁻¹ ≤ 1/1000 by rw [one_div]; gcongr,
    t, b, inv_le_one_of_one_le₀ hb.le, k, e⟩

private lemma chart_size {s R : ℕ} (hr : 1000 ≤ R) (hs : s ≤ R) :
    ((Concrete.ball (4*s)).card:ℝ) ≤ (R:ℝ)^3 := by
  have sub : Concrete.ball (4*s) ⊆ Concrete.box (5*R-1) := by
    intro v hv
    have h : rad v ≤ 4*s := (le_max_left _ _ : rad v ≤ hex v).trans (ball_mem.mp hv)
    exact (box_inside (by omega)).mpr (by omega)
  exact_mod_cast (Finset.card_le_card sub).trans (box_count hr)

def gateProduct (p : Period) (Y C : Cloud) (l τ : ℝ) (k : ℕ) (F : Patch) : Fun :=
  fun u => factor (support p (Run.move p (mobile C u) Y)) l τ (2^k) (shiftSite p C u ∘ F)

def wallProduct (p : Period) (C : Cloud) (b : ℝ) (k : ℕ) (F : Patch) : Fun :=
  fun u => ((lengths (shiftSite p C u ∘ F) 0 k).map fun t =>
    wallWeight (Real.sqrt (2^k)*t/b)).prod

private lemma shifted_lengths (k : ℕ) (G : Patch) (x : Plane) :
    lengths (End.shiftField (2^k) G x) 0 k = lengths G 0 k := by
  simp only [lengths, zero_add]
  refine List.map_inj_left.mpr fun t ht => congrArg frob ?_
  refine Rec.Fibre.test_shift (s := 2^k) (z := -x) (one_le_pow₀ (by decide)) ?_ ht
  intro v hv
  rw [End.shiftField, ite_eq_left (Orbit.inner_mem hv), sub_eq_add_neg]

private lemma walls :
    ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ (p : Period) (C X : Cloud) (b : ℝ) (k : ℕ)
      (F : Patch) (x : Plane), R⁻¹ ≤ b → b ≤ 1 → (2:ℝ)^k ≤ R →
      (∀ i ∈ Concrete.ball (4*2^k+1), ‖F i-x‖ ≤ R^2) →
      TwoCuts X R d (wallProduct p C b k F) := by
  obtain ⟨d, wall⟩ := contrast_jets 2
  refine ⟨d, ?_⟩
  filter_upwards [wall, eventually_ge_atTop (1:ℝ)] with R cut hr
  intro p C X b k F x hb ub hs near
  let G (u : Map) := shiftSite p C u ∘ F
  let W (u : Map) := End.shiftField (2^k) (G u) x
  have args (v : Lattice) (i : Fin 2) : polynomialArg X R 2 (fun u => W u v i) := by
    by_cases hv : v ∈ Concrete.ball (4*2^k+1)
    · simp only [W, End.shiftField, ite_eq_left hv]
      exact shiftSite_coord p C X hr (near v hv) i
    simp only [W, End.shiftField, ite_eq_right hv]
    exact polynomialArg.const X (by simp [sq_nonneg])
  have r2 := le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)
  have h := (cut X W args k (hs.trans r2) b
    ((inv_anti₀ (zero_lt_one.trans_le hr) r2).trans hb) (ub.trans (one_le_pow₀ hr)) 0).1
  unfold wallProduct
  simpa only [W, G, shifted_lengths] using h

-- All parameters below are simultaneous in the period, the root,
-- the level and the subset of sites that are allowed to move.
structure Estimates (a : Params) (j : ℕ) (p : Period) (l : ℝ) (k e d : ℕ) : Prop where
  one : 1 ≤ (a.R j:ℝ)
  small : a.τ ≤ 1/1000
  spacing : l ∈ Ioc (0:ℝ) (K₀ a)
  room : a.η ≤ p.L
  wide : SpokeScale (wider a)
  gate : ∀ Y, separated p a.η Y → (∀ y ∈ Y, y.1 ∈ p.domain) →
    ∀ (x : Plane) (F : Patch), F ∈ placements (support p Y) x (2^k) → ∀ C X,
      TwoCuts X (a.R j) e (gateProduct p Y C l a.τ k F)
  walls : ∀ (x : Plane) (F : Patch),
    (∀ v ∈ Concrete.ball (4*2^k+1), ‖F v-x‖ ≤ 20*(2^k:ℕ)*l) → ∀ C X,
      TwoCuts X (a.R j) d (wallProduct p C a.b k F)

theorem estimates (w : Window) :
    ∃ e d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j, (run a U).Spaced j →
      ∀ p : Period, a.radius j ≤ p.L → ∀ k ≤ a.topBit j,
        Estimates a j p ((run a U).spacing (birth a k)) k e d := by
  obtain ⟨m, star⟩ := star_jets w 1
  obtain ⟨e, prod⟩ := both_jets m 3
  obtain ⟨d, wall⟩ := walls
  refine ⟨e, d, ?_⟩
  filter_upwards [star, large_radius w (prod.and wall), scales w, spacing_gap w,
    wider_scale w, local_scale w, refill_scale w] with a stars jets prices gap wide sc rs
  intro n v U j sp p hp k hk
  let R := (a.R j:ℝ)
  let l := (run a U).spacing (birth a k)
  have born : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  have hl : l ∈ Ioc (0:ℝ) (K₀ a) := spacing_range v sp born
  have lower : 4*a.η ≤ l := gap _ (sp.1 _ born).1
  obtain ⟨small, tau, b, ub, price, eta⟩ := prices
  obtain ⟨all, walls'⟩ := jets n j
  have hr : 1 ≤ R := rs.one n j
  have big : 1000 ≤ a.R j := by
    exact_mod_cast (show (1000:ℝ) ≤ a.R j from
      (by norm_num : (1000:ℝ) ≤ 10^10).trans (rs.large.trans (radius_ge n j)))
  have size : 2^k ≤ a.R j := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
    (bit_count hr).2
  have rad : (2:ℝ)^k ≤ R := by unfold R; exact_mod_cast size
  have inv {t : ℝ} (pos : 0 < t) (cost : t⁻¹ ≤ a.β) : R⁻¹ ≤ t :=
    (inv_anti₀ (inv_pos.mpr pos) (cost.trans (radius_ge n j))).trans_eq (inv_inv t)
  have tl := inv v.2.2.2.2.2.2.1 tau
  have bl := inv v.2.2.2.2.2.2.2.1 b
  have el := inv v.2.2.1 eta
  have ll : R⁻¹ ≤ l := by linarith only [lower, el, v.2.2.1]
  have le : 20*l ≤ R := (mul_le_mul_of_nonneg_left hl.2 (by norm_num)).trans
    (price.trans (radius_ge n j))
  refine ⟨hr, small, hl, (period_bounds n sc hp).2.2.1, wide, ?_, ?_⟩
  · intro Y sep dom x F mem C X
    let factors (v : Lattice) := starMotion p Y C l a.τ (2*a.τ) 1.3
      (F v) (fun i => F (v+eu i))
    refine all (Concrete.ball (4*2^k)) X factors (chart_size big size) ?_
    intro i hi
    have st := stars n v j p hp Y sep dom
    refine st l a.τ (2*a.τ) 1.3 ?_ hl.2 ?_ ?_ ?_ (by linarith only [small])
      (by constructor <;> norm_num) (F i) (mem.2.2.1 (Orbit.inner_mem hi))
      (fun a => F (i+eu a)) (fun a => mem.2.2.1 (Rec.Fibre.step_mem hi a)) C X
    · rwa [pow_one]
    · rw [pow_one]; exact (show l ≤ R by linarith only [le, hl.1])
    · rwa [pow_one]
    rw [pow_one, two_mul, add_sub_cancel_right]
    exact tl
  intro x F near C X
  refine walls' p C X a.b k F x bl ub rad fun i hi => (near i hi).trans ?_
  rw [mul_right_comm, pow_two]
  exact mul_le_mul le (Nat.cast_le.mpr size) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Orient.Swap.Jet.BitJet
