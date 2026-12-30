import Order.PairJets
import Order.PowerJets

open LJ
noncomputable section
namespace Orient.Thin.Cluster

def factorAt (w : Window) (β η : ℝ) (p : Period) (y : Plane) (b : Bool) (z : Plane) :=
  pair w.m w.n β p (z-y) * (if b then edge η p z y else 1)

open Filter Topology
open scoped ContDiff Classical

namespace SwitchJets

private lemma pair_power (w : Window) (p : Period) {θ : ℝ} (hθ : 0 < θ) (u : Plane) :
    pair w.m w.n θ p u = pair w.m w.n 1 p u ^ θ := by
  unfold pair
  split
  · exact (Real.zero_rpow hθ.ne').symm
  rw [← Real.exp_mul]
  congr 1
  ring

private lemma pair_upper (w : Window) :
    ∃ V : ℝ, 0 < V ∧ ∀ p : Period, 4 < p.L → ∀ x y : Plane, ∀ θ : ℝ, 0 < θ →
      pair w.m w.n θ p (x-y) ≤ Real.exp (V*θ) := by
  obtain ⟨V,hV,h⟩ := potential_bounds w
  refine ⟨V,hV,fun p hp x y θ hθ => ?_⟩
  unfold pair
  split
  · exact (Real.exp_pos _).le
  have hv := (neg_le_neg (mul_le_of_le_one_right hV.le (K6_le_one p x y))).trans (h p hp x y).1
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hv hθ.le])

/- At order zero the spatial weight is only needed on the support of
the switch correction. No division by a pair factor is needed there. -/
private lemma pair_jets (w : Window) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : Period, 4 < p.L → ∀ β : ℝ, 8 ≤ β →
    ∀ x y : Plane, ∀ j : ℕ, j ≤ 7 → (1 ≤ j ∨ d p x y ≤ 2) →
      ‖iteratedFDeriv ℝ j (fun z => pair w.m w.n β p (z-y)) x‖ ≤
        D * (β^7 * K6 p x y * pair w.m w.n (β-7) p (x-y)) := by
  obtain ⟨V,hV,hv⟩ := pair_upper w
  obtain ⟨U,_,hu⟩ := unit_pair_jets w
  let M := max (Real.exp V) U
  have hM : 1 ≤ M := (Real.one_le_exp_iff.mpr hV.le).trans (le_max_left _ _)
  obtain ⟨D,hD,hd⟩ := power_jets hM
  refine ⟨max (Real.exp (V*7) * 3^6) D,by positivity,fun p hp β hβ x y j hj h => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hβ7 : 0 < β-7 := by linarith
  have hK := K6_pos p x y
  have hq := pair_nonneg w.m w.n (β-7) p (x-y)
  rw [iteratedFDeriv_comp_sub]
  by_cases e : j = 0
  · subst j
    have hk : 1 ≤ 3^6 * K6 p x y := by
      have := d_nonneg p x y
      rw [K6,← div_eq_mul_inv,one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith [h.resolve_left (by decide)]) _
    have he : pair w.m w.n β p (x-y) =
        pair w.m w.n 7 p (x-y) * pair w.m w.n (β-7) p (x-y) := by
      rw [pair_power w p hβ0,pair_power w p (by norm_num : (0:ℝ) < 7),pair_power w p hβ7,
        ← Real.rpow_add_of_nonneg (pair_nonneg _ _ _ _ _) (by norm_num) hβ7.le,
        add_sub_cancel]
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (pair_nonneg _ _ _ _ _),he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc
      _ ≤ Real.exp (V*7) * pair w.m w.n (β-7) p (x-y) :=
        mul_le_mul_of_nonneg_right (hv p hp x y 7 (by norm_num)) hq
      _ ≤ _ * (β^7 * (3^6 * K6 p x y)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by linarith : 1 ≤ β)) hk)
      _ = _ := by ring
  have h1 : pair w.m w.n 1 p (x-y) ≤ M := by
    refine (hv p hp x y 1 one_pos).trans ?_
    rw [mul_one]
    exact le_max_left _ _
  have ht := hd β hβ (pair w.m w.n 1 p) (x-y) (K6 p x y)
    ((pair_smooth hp w.hn w.hm one_pos).contDiffAt.of_le (by simp))
    (pair_nonneg _ _ _ _) h1 hK (K6_le_one _ _ _) (fun i hi hi' =>
      (hu p hp x y i hi hi').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le))
    j (Nat.one_le_iff_ne_zero.mpr e) hj
  rw [← funext (pair_power w p hβ0),← pair_power w p hβ7] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  simpa only [mul_assoc] using ht

private lemma edge_jets {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ ∀ p : Period, 4*η < p.L → ∀ (y : Plane) (b : Bool),
      let s := fun z => if b then edge η p z y else 1
      ContDiff ℝ ∞ s ∧ ∀ x : Plane, ∀ j : ℕ, j ≤ 7 → ‖iteratedFDeriv ℝ j s x‖ ≤ T := by
  choose M _ hm using periodicEdge_bounds hη
  obtain ⟨T,hT⟩ := ((Set.finite_Iic (7:ℕ)).image M).bddAbove
  refine ⟨max T 1,by positivity,fun p hp y b => ?_⟩
  cases b
  · change ContDiff ℝ ∞ (fun _ : Plane => (1:ℝ)) ∧ _
    refine ⟨contDiff_const,fun x j _ => ?_⟩
    by_cases e : j = 0
    · subst j; simp
    simp [iteratedFDeriv_const_of_ne e,le_trans zero_le_one (le_max_right T 1)]
  · have he : (fun z => if true then edge η p z y else 1) =
        fun z => periodicEdge η p (z-y) := funext fun z => edge_sub _ _ _ _
    rw [he]
    refine ⟨(periodicEdge_smooth hη hp).comp (contDiff_id.sub contDiff_const),fun x j hj => ?_⟩
    rw [iteratedFDeriv_comp_sub]
    exact (hm j p hp _).trans ((hT ⟨j,hj,rfl⟩).trans (le_max_left _ _))

private lemma product_jet {P S : Plane → ℝ} (hP : ContDiff ℝ ∞ P) (hS : ContDiff ℝ ∞ S)
    (x : Plane) {D R T : ℝ} (hD : 0 < D) (hR : 0 ≤ R) (hT : 0 < T)
    (hp : ∀ i : ℕ, i ≤ 7 → ‖iteratedFDeriv ℝ i P x‖ ≤ D * R)
    (hs : ∀ i : ℕ, i ≤ 7 → ‖iteratedFDeriv ℝ i S x‖ ≤ T) (j : ℕ) (hj : j ≤ 7) :
    ‖iteratedFDeriv ℝ j (fun z => P z * S z) x‖ ≤ (2^7 * D * T) * R := by
  have he : ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  refine (norm_iteratedFDeriv_mul_le hP hS x (n := j) (by simp)).trans ?_
  calc
    _ ≤ 2^j * (D * R) * T := by
      rw [← he,Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hp i ((Finset.mem_range_succ_iff.mp hi).trans hj))
        (by positivity)) (hs _ ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)
    _ ≤ 2^7 * (D * R) * T := by gcongr; norm_num
    _ = _ := by ring

private lemma factor_sub_one {w : Window} {L η β : ℝ} {p : Period} (hL : PairBudget w L)
    (hη : 0 < η) (hη' : η ≤ 1/4) (hp : 4 < p.L) (hβ : 1 ≤ β) (x y : Plane) (b : Bool) :
    |factorAt w β η p y b x - 1| ≤ Real.exp (L*β) * K6 p x y := by
  obtain ⟨hfar,hnear⟩ := hL hp hβ x y
  unfold factorAt
  by_cases hd : d p x y < 2
  · have hs : |if b then edge η p x y else 1| ≤ 1 := by
      split
      · rw [abs_of_nonneg (show 0 ≤ edge η p x y from (step_bounds _).1)]
        exact (step_bounds _).2
      simp
    have hP : |pair w.m w.n β p (x-y)| ≤ |interactionFactor w β p x y| := by
      unfold pair
      split
      · rw [abs_zero]; exact abs_nonneg _
      exact le_rfl
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_mul]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hs).trans hP) le_rfl).trans (hnear hd)
  have hnc : ¬∃ v, x-y+p.shift v = 0 := by
    rintro ⟨v,hv⟩
    have h := d_le p x y v
    rw [hv,norm_zero] at h
    exact hd (by linarith)
  rw [edge_far hη (by linarith),ite_self,mul_one,pair,ite_eq_right hnc]
  exact hfar

end SwitchJets

open SwitchJets in
theorem switch_bounds (w : Window) :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → η ≤ 1/4 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Period, 4 < p.L → ∀ β : ℝ, 8 ≤ β →
    ∀ (y : Plane) (b : Bool),
      let f := factorAt w β η p y b
      let g := fun z => pair w.m w.n β p (z-y) - f z
      let A := C * Real.exp (B*β)
      ContDiff ℝ 7 f ∧ ContDiff ℝ 7 g ∧ ∀ z : Plane,
      |f z - 1| ≤ A * K6 p z y ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 7 → ‖iteratedFDeriv ℝ r f z‖ ≤ A * K6 p z y) ∧
      (∀ r : ℕ, r ≤ 7 → ‖iteratedFDeriv ℝ r g z‖ ≤
        A * K6 p z y * (if d p z y ≤ 2*η then pair w.m w.n (β-7) p (z-y) else 0)) := by
  obtain ⟨V,hV,hv⟩ := pair_upper w
  obtain ⟨L,hL,hl⟩ := pair_budget w
  obtain ⟨D,hD,hd⟩ := pair_jets w
  -- Only the prefactor needs the derivative bounds for the switch.
  let B := max L (7+V)
  refine ⟨B,hL.trans_le (le_max_left _ _),fun η hη hη' => ?_⟩
  obtain ⟨T,hT,ht⟩ := edge_jets hη
  let E := 2^7 * D * T
  let C := max 1 (D + E)
  have hE : 0 < E := by unfold E; positivity
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : D + E ≤ C := le_max_right _ _
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun p hp β hβ y b => ?_⟩
  let P := fun z => pair w.m w.n β p (z-y)
  let S := fun z => if b then edge η p z y else 1
  let f := factorAt w β η p y b
  let g := P - f
  let A := C * Real.exp (B*β)
  have hβ0 : 0 < β := by linarith
  have hP : ContDiff ℝ ∞ P :=
    (pair_smooth hp w.hn w.hm hβ0).comp (contDiff_id.sub contDiff_const)
  obtain ⟨hS,hs⟩ := ht p (by linarith) y b
  have hf : ContDiff ℝ ∞ f := hP.mul (show ContDiff ℝ ∞ S from hS)
  refine ⟨hf.of_le (by simp),(hP.sub hf).of_le (by simp),fun z => ?_⟩
  have hK := K6_pos p z y
  have hL' : Real.exp (L*β) ≤ A :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ0.le)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hC)
  refine ⟨(factor_sub_one hl hη hη' hp (by linarith : 1 ≤ β) z y b).trans
    (mul_le_mul_of_nonneg_right hL' hK.le),?_⟩
  -- Both estimates use R. For f we absorb Q in the exponential; for g we retain it.
  let Q := pair w.m w.n (β-7) p (z-y)
  let R := β^7 * K6 p z y * Q
  have hQ : 0 ≤ Q := pair_nonneg _ _ _ _ _
  have hR : 0 ≤ R := by unfold R; positivity
  have hpow : β^7 ≤ Real.exp (7*β) := by
    have h : β ≤ Real.exp β := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact (pow_le_pow_left₀ hβ0.le h 7).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hB : 7 + V ≤ B := le_max_right _ _
  have hcost : β^7 * Q ≤ Real.exp (B*β) := by
    refine (mul_le_mul hpow (hv p hp z y (β-7) (by linarith)) hQ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hB hβ0.le])
  have hplain : C * R ≤ A * K6 p z y := by
    unfold R A
    rw [mul_right_comm (β^7),← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hC0.le) hK.le
  have hkeep : C * R ≤ A * K6 p z y * Q := by
    have hb : β^7 ≤ Real.exp (B*β) := hpow.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : 7 ≤ B) hβ0.le))
    unfold R A
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC0.le) hK.le) hQ
  have hj := hd p hp β hβ z y
  by_cases hnear : d p z y ≤ 2*η
  · have hpj (i : ℕ) (hi : i ≤ 7) : ‖iteratedFDeriv ℝ i P z‖ ≤ D * R :=
      hj i hi (.inr (by linarith))
    have hfj (i : ℕ) (hi : i ≤ 7) : ‖iteratedFDeriv ℝ i f z‖ ≤ E * R :=
      product_jet hP (show ContDiff ℝ ∞ S from hS) z hD hR hT hpj (hs z) i hi
    refine ⟨fun i _ hi => (hfj i hi).trans ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left hD.le).trans hC') hR).trans hplain),fun i hi => ?_⟩
    rw [ite_eq_left hnear]
    change ‖iteratedFDeriv ℝ i (P - f) z‖ ≤ A * K6 p z y * Q
    rw [iteratedFDeriv_sub_apply (hP.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp))]
    refine (norm_sub_le _ _).trans ((add_le_add (hpj i hi) (hfj i hi)).trans ?_)
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right hC' hR).trans hkeep
  have he : f =ᶠ[𝓝 z] P := by
    have hc : Continuous fun x : Plane => d p x y :=
      (continuous_d p).comp (f := fun x : Plane => (x,y)) (continuous_id.prodMk continuous_const)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hnear))] with x hx
    simp only [f,factorAt,edge_far hη hx.le,ite_self,mul_one,P]
  have hg : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [he] with x hx
    rw [show g x = P x - f x from rfl,hx,sub_self]
  constructor
  · intro i hi hi'
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    exact (hj i hi' (.inl hi)).trans ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hE.le).trans hC') hR).trans hplain)
  · intro i _
    change ‖iteratedFDeriv ℝ i g z‖ ≤ _
    rw [(hg.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,
      ite_eq_right hnear,mul_zero]

end Orient.Thin.Cluster
