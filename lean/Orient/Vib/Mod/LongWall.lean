import Orient.Vib.Mod.Rows

/-! Force of arbitrary long-wall sublists on one coordinate. The same
random variable dominates all choices of the sublist. -/
noncomputable section
open Filter Topology Set Real MeasureTheory Finset Orient.Vib.FinVol Orient.Vib.Cpl
namespace Orient.Vib.Mod

variable {M k : ℕ} {a : Params} {d : ℕ}

lemma penalty_force {c : ℝ} (hc : c ∈ Ioo (3/4:ℝ) 1) (x v : Vec d) :
    |fderiv ℝ (penalty c) x v| ≤ Radial.strength c ‖x‖*‖v‖ := by
  have h := Line.along ((penalty_smooth hc).contDiffAt (x := x)) v
  by_cases hx : x = 0
  · have w : (fun t : ℝ => penalty c (x+t • v)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(Line.affine x v 0).continuousAt.norm.eventually
        (gt_mem_nhds (show ‖x+(0:ℝ) • v‖ < 1/2 by simp [hx]))] with t ht
      rw [penalty,Radial.cut,ite_eq_left (by linarith [hc.1]),Radial.flat ht.le]
    rw [h.first.unique ((Line.const 0).congr w).first,abs_zero]
    exact mul_nonneg (Radial.positive hc.2 _) (norm_nonneg _)
  obtain ⟨b,u,p,hu,e⟩ := radius_line hx v
  have f := p.comp (Radial.smooth hc.2)
  simp only [zero_smul,add_zero] at f
  rw [h.first.unique f.first,abs_mul,abs_of_nonneg (Radial.monotone hc.2).deriv_nonneg]
  have j : |b| ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,← e]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hu)
  exact mul_le_mul (le_add_of_nonneg_right ((Radial.curvature hc.2).choose_spec _).1) j
    (abs_nonneg _) (Radial.positive hc.2 _)

lemma unit_argument (hb : 0 < a.b) (ht : 0 < a.β) (hβ : 384 ≤ a.b^2*a.β)
    (hm : 8*2^k ≤ M) (p : Idx M k) {v : Vec (dim M)} (hv : ‖v‖ ≤ 1) :
    ‖wallOp a p v‖ ≤ 1 := by
  have q : 8*2^p.2.1.val ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.2.1.isLt))).trans hm
  apply le_of_sq_le_sq _ zero_le_one
  refine (wall_dual hb ht q ((pack M).symm v) p.1 p.2.2).trans ?_
  have w := edges_bound ((pack M).symm v)
  rw [unpack_sq] at w
  rw [one_pow,div_mul_eq_mul_div,div_le_one (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  linarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]

def AtSite (i : Sites M) (v : Vec (dim M)) :=
  ∀ j, i ≠ j → (pack M).symm v j = 0

lemma off_site {v : Vec (dim M)} {i : Sites M} (h : AtSite i v)
    {p : Idx M k} (hp : p ∉ incident i k) : wallOp a p v = 0 := by
  change argument a p ((pack M).symm v) = 0
  rw [← map_zero (argument a p)]
  exact argument_congr _ _ fun j hj => h j (by rintro rfl; contradiction)

def wallDrive (a : Params) (n : ℕ) (S : Finset (Idx M k)) (z v : Vec (dim M)) :=
  ∑ p ∈ S, fderiv ℝ (fee n (wallOp a p)) z v

lemma fee_force (a : Params) (n : ℕ) (p : Idx M k) (z v : Vec (dim M)) :
    |fderiv ℝ (fee n (wallOp a p)) z v| ≤ strength a n p z * ‖wallOp a p v‖ := by
  have d := (penalty_smooth (E := Vec 4) (Radial.join_mem n)).differentiable (by norm_num)
  have e := (d _).hasFDerivAt.comp z (wallOp a p).hasFDerivAt
  rw [show fderiv ℝ (fee n (wallOp a p)) z = _ from e.fderiv]
  exact penalty_force (Radial.join_mem n) _ _

lemma long_force (hb : 0 < a.b) (ht : 0 < a.β) (hβ : 384 ≤ a.b^2*a.β)
    (hm : 8*2^k ≤ M) {i : Sites M} {v : Vec (dim M)} (h : AtSite i v) (hv : ‖v‖ ≤ 1)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (S : Finset (Idx M k))
    (hs : ∀ j ∈ S, r ≤ (2:ℝ)^j.2.1.val) (z : Vec (dim M)) :
    wallDrive a n S z v ^ 2 ≤ (r^6)⁻¹ * multiplierAt a n k 3 i z ^ 2 := by
  let g := fun j : Idx M k => fderiv ℝ (fee n (wallOp a j)) z v
  have e : ∑ j ∈ S, g j = ∑ j ∈ S ∩ incident i k, g j := by
    refine (sum_subset inter_subset_left ?_).symm
    intro p hp he
    have w := fee_force a n p z v
    rw [off_site h (fun q => he (mem_inter.mpr ⟨hp,q⟩)),norm_zero,mul_zero] at w
    exact abs_nonpos_iff.mp w
  have u : r^3 * |∑ j ∈ S, g j| ≤ multiplierAt a n k 3 i z := by
    rw [e]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum (s := S ∩ incident i k) (f := fun j => r^3*|g j|)
      (g := fun j => ((2:ℝ)^j.2.1.val)^3*strength a n j z) ?_) ?_
    · intro j hj
      exact mul_le_mul (pow_le_pow_left₀ hr.le (hs _ (mem_inter.mp hj).1) _)
        ((fee_force a n j z v).trans (mul_le_of_le_one_right (strength_nn _ _ _ _)
          (unit_argument hb ht hβ hm j hv))) (abs_nonneg _) (by positivity)
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun j _ _ => mul_nonneg (by positivity) (strength_nn _ _ j _))
  have q := pow_le_pow_left₀ (by positivity) u 2
  rw [mul_pow,sq_abs,← pow_mul] at q
  rw [le_inv_mul_iff₀ (by positivity)]
  exact q

theorem long_wall_budget (tr : MidpointTransport) (bl : BrascampLieb) :
    ∃ K > 0, ∀ {M k : ℕ} {a : Params} {U : Correction} {x c C t : ℝ},
      Valid a U x c C M → 8*2^k ≤ M → 0 < t → 1 ≤ c*a.b^2/9216*a.β →
      384 ≤ a.b^2*a.β → ∀ n (i : Sites M) r, 0 < r →
      ∃ f, Budget (measure (regularBase a U k x n) t) f (K/r^6) ∧
      ∀ v, AtSite i v → ‖v‖ ≤ 1 → ∀ S : Finset (Idx M k), (∀ j ∈ S, r ≤ (2:ℝ)^j.2.1.val) →
      ∀ z, wallDrive a n S z v ^ 2 ≤ f z := by
  obtain ⟨K,hK,h⟩ := multiplier_budget tr bl 3 (by decide : 2 ≠ 0)
  refine ⟨K,hK,?_⟩
  intro M k a U x c C t p hm ht hc hβ n i r hr
  rw [div_eq_inv_mul]
  exact ⟨_,(h p hm ht hc n i).mul (by positivity),fun _ hv q =>
    long_force p.base p.margin.beta hβ hm hv q n hr⟩

end Orient.Vib.Mod
