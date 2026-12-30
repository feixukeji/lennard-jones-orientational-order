import Order.TruncatedRow

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {x y : b.Space} {a : Params} {v : Copies b}

def linearBond (a : Params) (p : Period) (b : Record) (y : b.Space) (v : Copies b)
    (e : Bond b) : b.Space →L[ℝ] ℝ :=
  fderiv ℝ (fun u : b.Space => Gen.V a.w.m a.w.n
    ‖vectorAt p b y v e + jump b e.1 e.2 u‖) 0

theorem bond_taylor (hb : 0 < a.β) (ht : 0 < a.pairTol)
    (e : Bond b) (hz : vectorAt p b y v e ≠ 0) (rel : b.rel p a.pairTol y x) :
    term a p b y v (√a.β • (x-y)) e =
      a.β*(Gen.V a.w.m a.w.n ‖vectorAt p b x v e‖ -
        Gen.V a.w.m a.w.n ‖vectorAt p b y v e‖ - linearBond a p b y v e (x-y)) := by
  have diff (u w : b.Space) : jump b e.1 e.2 (u-w) =
      (b.pos u e.2 - b.pos w e.2) - (b.pos u e.1 - b.pos w e.1) := by
    have atLabel (i : b.Label) : value b (u-w) i = b.pos u i - b.pos w i := by
      cases i <;> simp [value,Record.pos]
    rw [jump,atLabel,atLabel]
  have zero : jump b e.1 e.2 0 = 0 := by simpa using diff y y
  have scale (t : ℝ) (w : b.Space) : jump b e.1 e.2 (t • w) = t • jump b e.1 e.2 w := by
    simpa only [zero,zero_add] using jump_linear e.1 e.2 0 w t
  have bound : ‖jump b e.1 e.2 (x-y)‖ ≤ a.pairTol * ‖vectorAt p b y v e‖ := by
    rw [diff]
    exact rel e.2 e.1 (v e.1 e.2)
  have shift : vectorAt p b y v e + jump b e.1 e.2 (x-y) = vectorAt p b x v e := by
    rw [diff]
    unfold vectorAt
    abel
  let F (w : b.Space) := Gen.V a.w.m a.w.n ‖vectorAt p b y v e + jump b e.1 e.2 w‖
  have smooth : ContDiffAt ℝ 2 F 0 := by
    have nz : vectorAt p b y v e + jump b e.1 e.2 0 ≠ 0 := by rwa [zero,add_zero]
    have reg : ContDiffAt ℝ 2 (jump b e.1 e.2) 0 :=
      ((jump_smooth e.1 e.2).of_le (by norm_num)).contDiffAt
    have radius : ContDiffAt ℝ 2 (fun w => ‖vectorAt p b y v e + jump b e.1 e.2 w‖) 0 :=
      (contDiffAt_const.add reg).norm ℝ nz
    have pos := (norm_pos_iff.mpr nz).ne'
    unfold F Gen.V
    exact ((contDiffAt_const.mul (radius.rpow_const_of_ne pos)).sub
      (contDiffAt_const.mul (radius.rpow_const_of_ne pos))).div_const _
  have slope (w : b.Space) :
      deriv (fun t : ℝ => Gen.V a.w.m a.w.n ‖vectorAt p b y v e + t • jump b e.1 e.2 w‖) 0 =
        linearBond a p b y v e w := by
    simpa only [F,linearBond,zero_add,scale] using (Mod.Line.along smooth w).first.deriv
  rw [term,scale,full_pair hb ht hz bound,shift,← scale (√a.β) (x-y),slope,
    map_smul,smul_eq_mul,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hb).ne']

end Orient.Vib.Pinned
