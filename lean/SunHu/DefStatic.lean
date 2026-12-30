import SunHu.DefCoverage

/-! From the static inputs of [SH] to the control of uncovered area in
Lemma 4.1. The continuous kernel argument avoids taking the pointwise
limit of a reciprocal lattice Fourier series. -/
open LJ Real MeasureTheory Finset Filter Topology
noncomputable section
namespace SunHu.Defect.Kernel

variable {p : Powers} {ι : Type} [Fintype ι] {M r R lo t : ℝ}
    {x : ι → Plane}

def excess (p : Powers) (t M : ℝ) (x : ι → Plane) :=
  energy p M (p.ell t) x - p.chem t*Fintype.card ι + p.g t*M^2

theorem ct_mono (p : Powers) (hp : 1 < lo) (ht : lo ≤ t) : p.ct lo ≤ p.ct t := by
  have a : 0 < lo := by linarith
  have z := a.trans_le ht
  have b := rpow_le_rpow a.le ht (sub_nonneg.mpr p.rho.le)
  have g := one_le_rpow hp.le (sub_nonneg.mpr p.rho.le)
  have u := mul_le_mul ht (sub_le_sub_right b 1) (sub_nonneg.mpr g) z.le
  unfold Powers.ct
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg (mul_nonneg p.n_pos.le (rpow_pos_of_pos p.a_pos _).le) p.gap.le)
  have e (s : ℝ) (h : 0 < s) : s*s^(p.m/p.n-1) = s^(p.m/p.n) := by
    rw [rpow_sub_one h.ne',mul_div_cancel₀ _ h.ne']
  linarith [e lo a,e t z]

namespace Minor
variable (u : Minor p)
def coercive (lo : ℝ) := p.ct lo/2*(p.k₀^2/(4*u.rowPrice))
theorem coercive_pos (h : 1 < lo) : 0 < u.coercive lo := by
  have a := u.rowPrice_pos
  have b := k_pos p
  have c := p.ct_pos h
  unfold coercive
  positivity

theorem field_cost (h : 1 < lo) (b : lo ≤ t) (mp : 0 < M)
    (rp : 0 < r) (sm : r ≤ 1) (hr : 1 ≤ R)
    (large : 50*u.C/(r^2*R^2) ≤ p.k₀/2)
    (sp : Separated (lift M x) r)
    (ground : p.e*Fintype.card ι ≤ energy p M p.a x) :
    u.coercive lo*(area M).real (farSet M R x) ≤ excess p t M x := by
  have a := u.far_cell_bound mp rp sm hr large sp
  have k := u.power_bound mp sp rp
  have e := energy_split p mp sp rp (zero_lt_one.trans (h.trans_le b))
  have m := ct_mono p h b
  have n := k_pos p
  have w := u.rowPrice_pos
  unfold coercive
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right m zero_le_two)
    (by positivity : 0 ≤ p.k₀^2/(4*u.rowPrice)*(area M).real (farSet M R x))).trans
  apply (mul_le_mul_of_nonneg_left a (half_pos (p.ct_pos (h.trans_le b))).le).trans
  unfold discrepancy excess
  have g := p.pressure_coefficient (zero_lt_one.trans (h.trans_le b))
  rw [Powers.chem,p.base_energy]
  linarith only [e,mul_le_mul_of_nonneg_left k (p.ct_pos (h.trans_le b)).le,
    mul_le_mul_of_nonneg_left ground (zero_le_one.trans (h.trans_le b).le),
    congrArg (fun q => q*(Fintype.card ι:ℝ)) g,congrArg (fun q => q*M^2) g]

theorem cutoff (rp : 0 < r) : ∃ R : ℝ, 1 ≤ R ∧ 50*u.C/(r^2*R^2) ≤ p.k₀/2 := by
  let w := 100*u.C/(p.k₀*r^2)
  let R := max 1 (√w)
  have a : 1 ≤ R := le_max_left _ _
  have b := zero_lt_one.trans_le a
  have c := k_pos p
  refine ⟨R,a,?_⟩
  have t : w ≤ R^2 := by
    exact (sqrt_le_left b.le).mp (le_max_right _ _)
  have z := (div_le_iff₀ (by positivity : 0 < p.k₀*r^2)).mp t
  rw [div_le_iff₀ (by positivity)]
  linarith

end Minor

/-- A finite array of unweighted copies, including all interactions
between them. The zero argument contributes zero for the exponents here. -/
def blockEnergy (p : Powers) (t M : ℝ) (x : ι → Plane) (n : ℕ) :=
  1/2 * pair (fun x y => p.potential (p.ell t * ‖x-y‖))
    (fun a : ι × ↥(block n) => lift M x (a.1,a.2.val)) (fun _ => 1)

theorem block_identity (p : Powers) (t M : ℝ) (x : ι → Plane) (n : ℕ) :
    blockEnergy p t M x n / (n:ℝ)^2 =
      1/2 * pair (localK (fun z => p.potential (p.ell t * ‖z‖)) (triHom M) n)
        x (fun _ => 1) := by
  unfold blockEnergy
  rw [mul_div_assoc]
  congr 1
  simp only [pair,field,one_mul,localK,replicate,lift,Fintype.sum_prod_type,sum_div,map_sub]
  apply sum_congr rfl
  intro i _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm,←sum_coe_sort]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [←sum_coe_sort]
  apply sum_congr rfl
  intro l _
  rw [add_sub_add_comm]

theorem period_limit (p : Powers) (tp : 0 < t) (mp : 0 < M)
    (sp : Separated (lift M x) r) (rp : 0 < r) :
    Tendsto (fun n : ℕ => blockEnergy p t M x n / (n:ℝ)^2) atTop
      (𝓝 (energy p M (p.ell t) x)) := by
  simp_rw [block_identity]
  unfold energy
  apply Tendsto.const_mul
  simp only [pair,field,one_mul]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact replicate_limit (shifted_potential p mp sp rp (p.ell_pos tp) j i)

/-- Boundary errors proportional to the linear size disappear without
any restriction on the constant depending on the original period. -/
theorem weak_limit (p : Powers) (tp : 0 < t) (mp : 0 < M)
    (sp : Separated (lift M x) r) (rp : 0 < r) {Y C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      Y*(n:ℝ)^2 ≤ blockEnergy p t M x n -
        p.chem t * (Fintype.card ι:ℝ) * n^2 + p.g t*M^2*n^2 + C*n) :
    Y ≤ excess p t M x := by
  have s := (((period_limit p tp mp sp rp).sub_const (p.chem t*Fintype.card ι)).add_const
    (p.g t*M^2)).add ((tendsto_const_nhds (x:=C)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [add_zero] at s
  apply ge_of_tendsto s
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn np
  have b : 0 < (n:ℝ) := by exact_mod_cast np
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos b)
  apply hn.trans
  exact le_of_eq (by field_simp)


def complete (M D : ℝ) (failed : Finset ι) (tiles : Set Plane) :=
  D + (failed.card:ℝ) + M^2 - (area M).real tiles

/-- A face covering, a separated lift and the static [SH] inputs
suffice for the first bound in Lemma 4.1. The constant is uniform in
the number of atoms and period, including t ranging above lo. -/
theorem area_control (p : Powers) (hlo : 1 < lo) (rp : 0 < r) (sm : r ≤ 1)
    (sharp : Gen.SharpMinorants) (pure : Gen.PureMinorants) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ U d : ℝ, 0 ≤ U → 0 < d →
    ∃ c : ℝ, 0 < c ∧ ∀ (t M : ℝ), lo ≤ t → 0 < M →
    ∀ (ι : Type) [Fintype ι] (x : ι → Plane), Separated (lift M x) r →
    ∀ (D : ℝ) (failed : Finset ι) (tiles : Set Plane),
      0 ≤ D → MeasurableSet tiles → CoversNear M R U x failed tiles →
      (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        d*(D+failed.card)*(n:ℝ)^2 ≤ blockEnergy p t M x n -
          p.chem t * (Fintype.card ι:ℝ)*n^2 + p.g t*M^2*n^2 + C*n) →
      c * complete M D failed tiles ≤ excess p t M x := by
  obtain ⟨H,h⟩ := sharp _ _ p.n_gt p.hm
  obtain ⟨u⟩ := minor_exists p pure
  obtain ⟨R,a,k⟩ := u.cutoff rp
  refine ⟨R,a,?_⟩
  intro U d up dp
  have P : 0 ≤ nearFee U := mul_nonneg (inv_nonneg.mpr unit_pos.le)
    (mul_nonneg (sq_nonneg _) Real.pi_pos.le)
  let c := min (d/(2*(1+nearFee U))) (u.coercive lo/2)
  have cp : 0 < c := lt_min (by positivity) (half_pos (u.coercive_pos hlo))
  refine ⟨c,cp,?_⟩
  intro t M ht mp κ _ x sp D failed tiles nn mm near boundary
  obtain ⟨C,b⟩ := boundary
  have w := weak_limit p (zero_lt_one.trans (hlo.trans_le ht)) mp sp rp b
  have e := u.field_cost hlo ht mp rp sm a k sp (sharp_ground (p:=p) mp sp rp h)
  have z := uncovered mp up mm near
  have t₁ := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < 2*(1+nearFee U))).mp
      (show c ≤ d/(2*(1+nearFee U)) from min_le_left _ _))
    (show 0 ≤ D+failed.card by positivity)
  have t₂ := mul_le_mul_of_nonneg_right
    (show c ≤ u.coercive lo/2 from min_le_right _ _)
    (measureReal_nonneg (μ:=area M) (s:=farSet M R x))
  unfold complete
  linarith only [w,e,t₁,t₂,mul_le_mul_of_nonneg_left z cp.le,
    mul_nonneg (mul_nonneg cp.le P) nn]

end SunHu.Defect.Kernel
