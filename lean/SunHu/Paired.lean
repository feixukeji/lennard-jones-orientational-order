import SunHu.Boltzmann

/-! The second difference needed for the two DLR translations.
Relative displacements allow arbitrarily small original separations. -/
open LJ LJ.Low MeasureTheory Real
noncomputable section
namespace SunHu.Cutoff

def second (f : ℝ → ℝ) (v z : Plane) :=
  f ‖v+z‖ + f ‖v-z‖ - 2*f ‖v‖

private theorem sq_pow (s : ℝ) (x : Plane) :
    (‖x‖^2)^(-(s/2)) = ‖x‖^(-s) := by
  rw [←Real.rpow_natCast_mul (norm_nonneg x)]
  norm_num
  ring_nf

theorem power_second {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z : Plane, w ≠ 0 → ‖z‖ ≤ ‖w‖/4 →
      |second (fun t => t^(-s)) w z| ≤ C*‖w‖^(-s)*(‖z‖/‖w‖)^2 := by
  let p := s/2
  have hp := half_pos hs
  obtain ⟨K,hK,t⟩ := pow_expand hp
  refine ⟨2*K+2*p+4*p*(p+1),by unfold p; positivity,?_⟩
  intro w z wn b
  let d := ‖z‖/‖w‖
  let c := Inner.inner ℝ w z / ‖w‖^2
  let q := ‖w‖^(-s)
  have pw := norm_pos_iff.mpr wn
  have pq : 0 < q := rpow_pos_of_pos pw _
  have k : |c| ≤ d := by
    unfold c d
    rw [abs_div,abs_of_pos (sq_pos_of_pos pw),div_le_div_iff₀ (sq_pos_of_pos pw) pw]
    linarith [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w z) pw.le]
  have g := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at g
  have a : d ≤ 1 := (div_le_one pw).mpr (by linarith)
  have h : K*q*d^3 ≤ K*q*d^2 := by
    rw [pow_succ d 2,←mul_assoc]
    exact mul_le_of_le_one_right (by positivity) a
  have p1 := t w z wn b
  have p2 := t w (-z) wn (by simpa using b)
  rw [bf_neg,pL,inner_neg_right,norm_neg,←sub_eq_add_neg] at p2
  rw [pL] at p1
  simp only [bf_pH,sq_pow,←div_pow] at p1 p2
  have e : 0 ≤ 4*p*(p+1)*q*(d^2-c^2) :=
    mul_nonneg (by unfold p; positivity) (sub_nonneg.mpr g)
  have e' : 0 ≤ 4*p*(p+1)*q*(d^2+c^2) := by unfold p; positivity
  have e'' : 0 ≤ 2*p*q*d^2 := by unfold p; positivity
  unfold second
  rw [abs_le]
  rw [neg_div] at p2
  have h1 := abs_le.mp p1
  have h2 := abs_le.mp p2
  dsimp only [d,c,p,q] at e e' e'' h ⊢
  constructor <;> linarith only [h1,h2,h,e,e',e'']

def weight (p : Powers) (v : Plane) := ‖v‖^(-p.m)+‖v‖^(-p.n)

theorem potential_second (p : Powers) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w z : Plane, w ≠ 0 → ‖z‖ ≤ ‖w‖/4 →
    |second p.potential w z| ≤ C*weight p w*(‖z‖/‖w‖)^2 := by
  obtain ⟨K,hK,u⟩ := power_second p.m_pos
  obtain ⟨D,hD,v⟩ := power_second p.n_pos
  have hm := p.m_pos
  have hn := p.n_pos
  have gap := p.gap
  refine ⟨(p.n*K+p.m*D)/(p.m-p.n),by positivity,?_⟩
  intro w z e f
  have a := mul_le_mul_of_nonneg_left (u w z e f) hn.le
  have b := mul_le_mul_of_nonneg_left (v w z e f) hm.le
  have eq : second p.potential w z =
      (p.n*second (fun t => t^(-p.m)) w z - p.m*second (fun t => t^(-p.n)) w z)/(p.m-p.n) := by
    unfold second Powers.potential Gen.V
    ring
  rw [eq,abs_div,abs_of_pos gap,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ gap.le
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hm,abs_of_pos hn,weight]
  linarith [show 0 ≤ p.m*D*‖w‖^(-p.m)*(‖z‖/‖w‖)^2 by positivity,
    show 0 ≤ p.n*K*‖w‖^(-p.n)*(‖z‖/‖w‖)^2 by positivity]




def deltaV (p : Powers) (r : ℝ) (n : ℕ) (v x y : Plane) :=
  second p.potential (x-y) ((cut r n x - cut r n y) • v)

theorem pair_cost (p : Powers) (v : Plane) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (r : ℝ) (n : ℕ), 0 < r → 0 < n → 4*‖v‖ ≤ r*den n → ∀ x y : Plane, x ≠ y →
    |deltaV p r n v x y| ≤ C * weight p (x-y)*(majorant r n x + majorant r n y) := by
  obtain ⟨K,hK,g⟩ := potential_second p
  refine ⟨K*‖v‖^2,by positivity,?_⟩
  intro r n hr hn b x y ne
  have h : ‖(cut r n x-cut r n y) • v‖ ≤ ‖x-y‖/4 := by
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (lip hr hn x y) (norm_nonneg _)).trans
    rw [div_div,div_mul_eq_mul_div,div_le_iff₀ (mul_pos hr (dp hn))]
    linarith [mul_le_mul_of_nonneg_left b (norm_nonneg (x-y))]
  apply (g _ _ (sub_ne_zero.mpr ne) h).trans
  rw [norm_smul,Real.norm_eq_abs,div_pow,mul_pow,sq_abs]
  have pp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have nn : 0 ≤ K*weight p (x-y) := by unfold weight; positivity
  rw [←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos pp)]
  linarith [mul_le_mul_of_nonneg_left (difference hr hn x y)
    (mul_nonneg nn (sq_nonneg ‖v‖))]

theorem weight_integrable (p : Powers) {β : ℝ} (hp : 0 < β) :
    Integrable (fun x => weight p x * exp (-β*p.potential ‖x‖)) := by
  simp only [weight,add_mul]
  exact (p.radial_int hp p.hm.le le_rfl).add (p.radial_int hp le_rfl p.hm.le)

end SunHu.Cutoff

