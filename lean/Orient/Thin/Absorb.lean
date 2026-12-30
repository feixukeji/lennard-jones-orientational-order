import Orient.Thin.Mark

/-! Use the repulsion of the marked rejection to pay for a derivative.
The other rejected particles will be integrated with their original
weights and an additional single-point field. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable {w : Window} {p : Period} {η β μ M C D : ℝ} {k : ℕ}
  {X Y : Sites} {a y : Plane}

def Reserve (w : Window) (η K : ℝ) : Prop :=
  ∀ {p : Period} {β μ M : ℝ}, Regime w p β μ η M →
  ∀ {X : Sites}, OnTorus p X → hard η p X ≠ 0 →
  ∀ {a y : Plane}, a ∈ X → y ∈ p.domain → y ∉ X →
    fullSum w.m w.n p (a-y) ≤ siteCost w p μ X {y} + K

lemma single_cost (w : Window) (hp : 4 < p.L) (μ : ℝ) (hX : OnTorus p X)
    (hy : y ∈ p.domain) (hne : y ∉ X) :
    siteCost w p μ X {y} =
      p.action w.m w.n μ (conf {y}) + wx w.m w.n (p.lift (conf X)) y := by
  have hY : OnTorus p {y} := by simpa [OnTorus]
  have hd : Disjoint X {y} := by simpa using hne
  rw [siteCost,action_conf w hp μ hX hY hd,
    p.interaction_comm hp (by linarith [w.hn]) w.hm,
    Period.interaction,central_sum,sites_conf hY,Finset.sum_singleton]
  ring

lemma reserve_exists (w : Window) (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧ Reserve w η K := by
  have hn : 2 < w.n := by linarith [w.hn]
  obtain ⟨D,hD,hV,_⟩ := V_bounds hn w.hm
  obtain ⟨A,hA,h⟩ := packing_field hn
  let B := D*(A/η^4)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨2*B+|w.hi|,by positivity,fun {p β μ M} hr {X} hX hh {a y} ha hy hne => ?_⟩
  have hlow (T : Config) (hs : Spaced η T) : -B ≤ wx w.m w.n T y := by
    have hb := h hη (by linarith [hr.hs]) hs y
    refine le_trans ?_ (Exp.inter_ge hn w.hm hV (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb))
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hb) hD.le)
  have hY : OnTorus p {y} := by simpa [OnTorus]
  have hL : η ≤ p.L := by linarith [hr.hp,hr.hs]
  have h1 : -B ≤ wx w.m w.n (p.lift (conf {y})) y := by
    refine hlow _ (lift_spaced hL _ ?_)
    rw [hY.central]
    simp
  have h2 : -B ≤ wx w.m w.n (p.lift (conf (X.erase a))) y := by
    refine hlow _ (lift_spaced hL _ fun z hz q hq he =>
      (hard_sep hr.hη hh z (Finset.mem_erase.mp hz.1).2 q (Finset.mem_erase.mp hq.1).2 he).le)
  have h3 : p.action w.m w.n μ (conf {y}) =
      1/2 * wx w.m w.n (p.lift (conf {y})) y - μ := by
    rw [Period.action,p.energy_eq hn w.hm,Period.interaction,central_sum,sites_conf hY,
      Finset.sum_singleton,hY.central,ncard_coe_finset,Finset.card_singleton,Nat.cast_one,mul_one]
  have he : wx w.m w.n (p.lift (conf X)) y =
      fullSum w.m w.n p (a-y) + wx w.m w.n (p.lift (conf (X.erase a))) y := by
    have h4 := interaction_ins w (hX.mono (Finset.erase_subset a X)) (hX _ ha)
      (Finset.notMem_erase a X) {y}
    rw [Finset.insert_erase ha,p.interaction_comm hr.hp hn w.hm,
      p.interaction_comm hr.hp hn w.hm (conf (X.erase a)),field_eq hr.hp hn w.hm,
      sites_conf hY,Finset.sum_singleton] at h4
    simp only [Period.interaction,central_sum,sites_conf hY,Finset.sum_singleton] at h4
    exact h4
  rw [single_cost w hr.hp μ hX hy hne,h3,he]
  linarith [hr.hμ,le_abs_self w.hi]

def feeConst (C D K : ℝ) := C * Real.exp (K+2) + D

private lemma absorb_real {q s K r : ℝ} (hb : 1 ≤ β) (hq : 2 ≤ q)
    (hs : s ≤ q+K) (hc : 0 < C) (hd : 0 < D) (hr : 0 ≤ r) :
    Real.exp (-β*q) * (β*C*r*Real.exp s + D*r) ≤
      feeConst C D K * Real.exp (-β) * r := by
  have hb' := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp β)
  have h1 : -β*q + β + s ≤ K+2 + -β := by nlinarith
  have h2 : -β*q ≤ -β := by nlinarith
  have e : β * (Real.exp (-β*q) * Real.exp s) ≤ Real.exp (K+2) * Real.exp (-β) := by
    refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold feeConst
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ C*r by positivity),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (show 0 ≤ D*r by positivity)]

def fieldFactor (w : Window) (β : ℝ) (p : Period) (y : Plane) (T : Config) :=
  ex (-β * wx w.m w.n (p.lift T) y)

def markBound (w : Window) (β μ η H : ℝ) (p : Period) (X : Sites)
    (a y : Plane) (T : Config) : ℝ≥0∞ :=
  ENNReal.ofReal (H * Real.exp (-β) * envelope w.n p (a-y)) *
    (fieldFactor w β p y T * integrand w β μ η p (conf X) T)

lemma fee_absorbed {K : ℝ} (hs : Reserve w η K) (hc : GradCosts w η C D)
    (h : Regime w p β μ η M) (hX : OnTorus p X) (hh : hard η p X ≠ 0)
    (ha : p.fold a ∈ X) (hY : Admissible p X Y) (hy : y ∈ Y) (hnear : Anchored η p X Y) :
    ENNReal.ofReal (Real.exp (-β * siteCost w p μ X Y) * fee w p β C D a y *
      priority η p X (Y.erase y)) ≤
      markBound w β μ η (feeConst C D K) p X a y (conf (Y.erase y)) := by
  have h0 : y ∉ X := fun hx => Finset.disjoint_left.mp hY.2 hx hy
  have hym := hY.1 y hy
  have hs' := hs h hX hh ha hym h0
  rw [fullSum_fold] at hs'
  have h1 : Admissible p X {y} := ⟨by simpa using hym,by simpa using h0⟩
  have hA : Anchored η p X {y} := by simpa [Anchored] using hnear y hy
  have h2 : 2 ≤ siteCost w p μ X {y} := by
    obtain ⟨z,hz,h3⟩ := h.costly hX hh h1 hA (Finset.singleton_nonempty y)
    obtain rfl := Finset.mem_singleton.mp hz
    have h4 : siteCost w p μ X ∅ = 0 := by simp [siteCost]
    rw [Finset.erase_singleton,h4] at h3
    linarith [h.hM]
  have hE : Admissible p X (Y.erase y) :=
    ⟨fun _ hz => hY.1 _ (Finset.mem_erase.mp hz).2,hY.2.mono_right (Finset.erase_subset _ _)⟩
  have he := siteCost_step w h.hp μ hX h1 (Finset.mem_singleton_self y) hE (by simp)
  have h4 : siteCost w p μ X ∅ = 0 := by simp [siteCost]
  rw [Finset.singleton_union,Finset.insert_erase hy,Finset.erase_singleton,Finset.empty_union,h4] at he
  have h3 : Real.exp (-β * siteCost w p μ X Y) =
      Real.exp (-β * siteCost w p μ X {y}) *
        (Real.exp (-β * wx w.m w.n (p.lift (conf (Y.erase y))) y) *
          Real.exp (-β * siteCost w p μ X (Y.erase y))) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    linarith [congrArg (β * ·) he]
  have h5 : 0 ≤ feeConst C D K := by
    have := hc.1; have := hc.2.1
    unfold feeConst; positivity
  have h6 := envelope_nonneg w.n p (a-y)
  rw [markBound,integrand_conf w β μ η hX hE.1,siteMass,fieldFactor,ex,ex,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity),h3]
  have h7 := (priority_bounds η p X (Y.erase y)).1
  have h8 : Real.exp (-β * siteCost w p μ X {y}) * fee w p β C D a y ≤
      feeConst C D K * Real.exp (-β) * envelope w.n p (a-y) :=
    absorb_real h.hb h2 hs' hc.1 hc.2.1 h6
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right h8 (show 0 ≤ Real.exp (-β * wx w.m w.n
      (p.lift (conf (Y.erase y))) y) * (Real.exp (-β * siteCost w p μ X (Y.erase y)) *
        priority η p X (Y.erase y)) by positivity)))

end Orient.Thin
