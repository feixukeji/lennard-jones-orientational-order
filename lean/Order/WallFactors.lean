import Order.CompareLayer

noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

def testAt {k : ℕ} (d : Mod.Test k) : Patch →ₗ[ℝ] Vec 4 :=
  fourCoords.comp (testMap (List.get_mem _ d))

def wallArgument (a : Params) {k : ℕ} (d : Mod.Test k) (q : Patch) :=
  (√(2^k)/(a.b*√a.β)) • testAt d q

def wallShift (a : Params) (n : ℕ) {k : ℕ} (d : Mod.Test k) (h q : Patch) :=
  fderiv ℝ (Mod.penalty (Radial.join n)) (wallArgument a d q) ((√(2^k)/a.b) • testAt d h)

def wallWeight (a : Params) (n : ℕ) {k : ℕ} (d : Mod.Test k) (q : Patch) :=
  1+(wallScale a k / spinRate k * Radial.strength (Radial.join n) ‖wallArgument a d q‖)^2

lemma testAt_bound {k : ℕ} (d : Mod.Test k) (X : Patch) {D : ℝ} (hd : 0 ≤ D)
    (size : ∀ v, hex v ≤ 4*2^k → ‖X v‖ ≤ D) : ‖testAt d X‖ ≤ 240*D := by
  let b : Record := ⟨[],∅,0,1,0,0,∅⟩
  let i : TestIndex b k := (⟨0,Nat.zero_lt_one⟩,⟨⟨k,Nat.lt_succ_self k⟩,d⟩)
  have bound : ‖testAt d X‖^2 ≤ 55296*D^2 :=
    testCoords_bound i X (sq_nonneg D) fun v hv =>
      pow_le_pow_left₀ (norm_nonneg _) (size v (Rec.Fibre.in_ball.mp hv)) 2
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [bound,sq_nonneg D]

lemma wall_factors {a : Params} (hb : 0 < a.b) (small : a.b ≤ 1) (beta : 1 ≤ a.β)
    (n : ℕ) {k : ℕ} (d : Mod.Test k) (h : Patch) {D : ℝ} (hd : 0 ≤ D)
    (size : ∀ v, hex v ≤ 4*2^k → ‖h v‖ ≤ D) (q : Patch) :
    let W := 40000000*spinRate k
    |wallShift a n d h q| ≤ W*D*wallWeight a n d q ∧
    ∀ q' : Patch, ∀ g ≥ (0:ℝ), (∀ v, hex v ≤ 4*2^k → ‖q v-q' v‖^2 ≤ g) →
      |wallShift a n d h q - wallShift a n d h q'| ≤
        W*(D^2*(wallWeight a n d q + wallWeight a n d q')+g) := by
  intro W
  let s := √((2:ℝ)^k)/a.b
  let Y := s • testAt d h
  let R (X : Patch) := Radial.strength (Radial.join n) ‖wallArgument a d X‖
  let Z (X : Patch) := wallScale a k / spinRate k * R X
  have rate := spinRate_pos k
  have wp : 0 ≤ W := by unfold W; positivity
  have rn (X) : 0 ≤ R X := Radial.positive (Radial.join_mem n).2 _
  have zn (X) : 0 ≤ Z X := mul_nonneg (by unfold wallScale; positivity) (rn X)
  have scale (X) : R X * wallScale a k = spinRate k * Z X := by
    unfold Z
    rw [← mul_assoc,mul_div_cancel₀ _ rate.ne',mul_comm]
  have one : 1 ≤ s := (one_le_div hb).mpr (small.trans (Real.one_le_sqrt.mpr
    (one_le_pow₀ (by norm_num))))
  have sp := zero_lt_one.trans_le one
  have sq : s^2 = wallScale a k := by
    rw [wallScale,show s = √((2:ℝ)^k)/a.b from rfl,div_pow,Real.sq_sqrt (by positivity)]
  have dir : ‖Y‖ ≤ s*(240*D) := by
    unfold Y
    rw [norm_smul,Real.norm_of_nonneg sp.le]
    exact mul_le_mul_of_nonneg_left (testAt_bound d h hd size) sp.le
  constructor
  · have le : s ≤ wallScale a k := sq ▸ le_self_pow₀ one (by decide : (2:ℕ) ≠ 0)
    have weight : Z q ≤ 1+Z q^2 := by linarith only [sq_nonneg (Z q-1/2)]
    calc
      |wallShift a n d h q| ≤ R q * ‖Y‖ := Mod.penalty_force (Radial.join_mem n) _ _
      _ ≤ R q * (wallScale a k*(240*D)) := mul_le_mul_of_nonneg_left
        (dir.trans (mul_le_mul_of_nonneg_right le (by positivity))) (rn q)
      _ = 240*spinRate k*D*Z q := by rw [← mul_assoc,scale]; ring
      _ ≤ W*D*wallWeight a n d q := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (240:ℝ) ≤ 40000000)
          rate.le) hd) weight (zn q) (mul_nonneg wp hd)
  intro q' g hg gap
  let x := wallArgument a d q
  let y := wallArgument a d q'
  have arg : ‖x-y‖ ≤ s*(240*√g) := by
    have change : ‖testAt d (q-q')‖ ≤ 240*√g :=
      testAt_bound d _ (sqrt_nonneg _) fun v hv => le_sqrt_of_sq_le (gap v hv)
    have le : √((2:ℝ)^k)/(a.b*√a.β) ≤ s := by
      rw [← div_div]
      exact div_le_self sp.le (Real.one_le_sqrt.mpr beta)
    unfold x y wallArgument
    rw [← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul le change (norm_nonneg _) sp.le
  have prod : ‖x-y‖*‖Y‖ ≤ wallScale a k * (240^2*D*√g) :=
    (mul_le_mul arg dir (norm_nonneg _) (by positivity)).trans_eq (by rw [← sq]; ring)
  let M := Mod.avgH (Mod.penalty (Radial.join n)) x y
  have nn : 0 ≤ 560*(R q+R q') := mul_nonneg (by norm_num) (add_nonneg (rn q) (rn q'))
  have hess : ‖M‖ ≤ 560*(R q+R q') := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm nn fun u hu =>
      ContinuousLinearMap.opNorm_le_of_unit_norm nn fun v hv => ?_
    rw [Real.norm_eq_abs]
    exact Mod.avg_wall_entry n x y hu.le hv.le
  have young (z : ℝ) : z*D*√g ≤ D^2*(1+z^2)+g/2 := by
    linarith only [sq_nonneg (z*D-√g),sq_nonneg (z*D),sq_nonneg D,Real.sq_sqrt hg]
  have both : (Z q+Z q')*D*√g ≤ D^2*((1+Z q^2)+(1+Z q'^2))+g := by
    linarith only [young (Z q),young (Z q')]
  rw [wallShift,wallShift,← Mod.avgH_drive (Mod.penalty_smooth (Radial.join_mem n))]
  calc
    |M (x-y) Y| ≤ ‖M‖*‖x-y‖*‖Y‖ := Mod.bilinear_bound _ _ _
    _ ≤ 560*(R q+R q') * (wallScale a k * (240^2*D*√g)) := by
      rw [mul_assoc]
      exact mul_le_mul hess prod (by positivity) nn
    _ = (560*240^2)*spinRate k*((Z q+Z q')*D*√g) := by
      rw [← mul_assoc,mul_assoc (560:ℝ),add_mul,scale,scale]
      ring
    _ ≤ W*(D^2*(wallWeight a n d q + wallWeight a n d q')+g) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (560:ℝ)*240^2 ≤ 40000000) rate.le)
        both (mul_nonneg (mul_nonneg (add_nonneg (zn q) (zn q')) hd) (sqrt_nonneg _)) wp

end Orient.Vib.Pinned.Net
