import Order.BoundedGap

/-! Mean estimates below the scale set by the mass. Short parallel
segments start at the free sites. We sample the nearest label on each
segment, with the original label prescribed at its starting point. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

def ray (l : ℝ) (x : Plane) (k : ℕ) :=
  x + (k:ℝ) • ((l/4) • pt (eu 0))

lemma ray_zero (l : ℝ) (x : Plane) : ray l x 0 = x := by simp [ray]

lemma ray_distance {l : ℝ} (hl : 0 < l) (x : Plane) (k j : ℕ) :
    ‖ray l x k-ray l x j‖ = |(k:ℝ)-j| * (l/4) := by
  rw [ray,ray,add_sub_add_left_eq_sub,← sub_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ l/4),Rigid.unit_norm,mul_one]

lemma ray_step {l : ℝ} (hl : 0 < l) (x : Plane) (k : ℕ) :
    ‖ray l x (k+1)-ray l x k‖ ≤ l/4 := by
  rw [ray_distance hl,Nat.cast_succ,add_sub_cancel_left,abs_one,one_mul]

def scan {b : Record} (p : Period) (y : b.Space) (l : ℝ) (i : Fin b.free) (k : ℕ) :=
  if k = 0 then Sum.inr i else sample p b y (.inr i) (ray l (y i) k)

lemma scan_near {b : Record} (p : Period) (y : b.Space) (l : ℝ) (i : Fin b.free) (k : ℕ) :
    Closest p b y (ray l (y i) k) (scan p y l i k) := by
  unfold scan
  split
  next eq =>
    rw [eq,ray_zero]
    exact closest_at p b y _ _ (p.sep_self _)
  exact sample_closest p b y _ _

def raySum {b : Record} (p : Period) (y : b.Space) (l : ℝ) (J : Finset (Fin b.free))
    (H : ℕ) (E : Fin b.free → ℝ) :=
  ∑ i ∈ J, ∑ k ∈ range H, spend p y l E (ray l (y i) k)

def rayCost : ℝ := 50*37^2

lemma rayCost_pos : 0 < rayCost := by unfold rayCost; positivity

lemma ray_preserves (p : Period) (l : ℝ) (x y : Plane) (k : ℕ) :
    sepDist p (ray l x k) (ray l y k) = sepDist p x y := by
  unfold ray sepDist
  simp only [add_sub_add_right_eq_sub]

end Orient.Vib.Pinned
