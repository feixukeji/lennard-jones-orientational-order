import SunHu.DefGrid

/-! The period MΛ of (4.1), in spacing units and after applying Q⁻¹.
The two real coordinates in the lattice basis carry the max norm. -/
open LJ LJ.Local Real
noncomputable section
namespace SunHu.Defect

def triangular : ℝ × ℝ →+ Plane where
  toFun x := !₂[x.1+x.2/2,√3/2*x.2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring

theorem tri_sq (x : ℝ × ℝ) :
    ‖triangular x‖^2 = x.1^2+x.1*x.2+x.2^2 := by
  rw [norm_sq_coord]
  simp [triangular]
  linarith [congrArg (fun z : ℝ => z*x.2^2)
    (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

theorem tri_lower (x : ℝ × ℝ) :
    ‖x‖/2 ≤ ‖triangular x‖ := by
  rw [←pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide),
    tri_sq,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |x.1| |x.2| with e|e
  · rw [max_eq_right e,div_pow,sq_abs]
    linarith [sq_nonneg (2*x.1+x.2),sq_nonneg x.2]
  · rw [max_eq_left e,div_pow,sq_abs]
    linarith [sq_nonneg (x.1+2*x.2),sq_nonneg x.1]

theorem tri_upper (x : ℝ × ℝ) :
    ‖triangular x‖ ≤ 2*‖x‖ := by
  rw [←pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (show (2:ℕ) ≠ 0 by decide),
    tri_sq,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have l := pow_le_pow_left₀ (abs_nonneg _) (le_max_left |x.1| |x.2|) 2
  have h := pow_le_pow_left₀ (abs_nonneg _) (le_max_right |x.1| |x.2|) 2
  rw [sq_abs] at l h
  linarith [sq_nonneg (x.1-x.2),sq_nonneg x.1]

theorem tri_onto : Function.Surjective triangular := by
  intro y
  refine ⟨(y 0-y 1/√3,2*y 1/√3),?_⟩
  ext i
  fin_cases i <;> simp [triangular]
  field_simp
  ring

def triHom (M : ℝ) : ℤ × ℤ →+ Plane where
  toFun := triPoint M
  map_zero' := LJ.Low.triPoint_zero' _
  map_add' := LJ.Low.triPoint_add' M

def period (M : ℝ) := (triHom M).range

theorem period_closed {M : ℝ} (p : 0 < M) : IsClosed (period M : Set Plane) := by
  have s : Pairwise (fun x y => M ≤ dist (triHom M x) (triHom M y)) := by
    intro x y ne
    change M ≤ dist (triPoint M x) (triPoint M y)
    rw [dist_eq_norm,←LJ.Low.triPoint_sub']
    exact LJ.Low.norm_triPoint_pos p (sub_ne_zero.mpr ne)
  exact (Metric.isClosedEmbedding_of_pairwise_le_dist p s).isClosed_range

theorem period_eq (M : ℝ) (z : Plane) :
    z ∈ period M ↔ ∃ i j : ℤ, z = triangular (M*i,M*j) := by
  have a (i j : ℤ) : triHom M (i,j) = triangular (M*i,M*j) := by
    ext l
    fin_cases l <;> simp [triHom,triPoint,triangular] <;> ring
  rw [period,AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨i,j,a _ _⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨(i,j),a i j⟩

def hexagonal {M : ℝ} (p : 0 < M) : Lattice (period M) M :=
  ⟨triangular,tri_onto,tri_lower,tri_upper,period_eq M,p⟩

end SunHu.Defect
