import Orient.Evo.Low.Charts
import Orient.Evo.Low.Site
import Orient.Rigid.Star

/-! Uniqueness for actual gate placements, including clouds without a hard
core. The exclusion test at the root identifies the whole set of spokes. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Dyn
open Concrete

variable {l τ : ℝ} {S : Set Plane} {x : Plane} {y z : Fin 6 → Plane}

def Bright (S : Set Plane) (l τ : ℝ) (x : Plane) (y : Fin 6 → Plane) :=
  Concrete.star S l τ (2*τ) 1.3 x y ≠ 0

lemma fall_bound {a b x : ℝ} (h : a < b) (t : fall a b x ≠ 0) : x < b := by
  by_contra! d
  have e := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr d) (sub_nonneg.mpr h.le)
  simp [fall,step01,stepFn,not_lt.mpr e] at t

namespace Bright
variable (h : Bright S l τ x y)
include h

lemma tests (p : 0 < τ) (k : Fin 6) : err l (y k-x) < 2*τ ∧
    err l (y (k+1)-y k) < 2*τ ∧ 0 < Local.cross (y k-x) (y (k+1)-x) := by
  have nz : fall τ (2*τ) (err l (y k-x)) * fall τ (2*τ) (err l (y (k+1)-y k)) *
      rise (1/2) (3/4) (Local.cross (y k-x) (y (k+1)-x) / l^2) ≠ 0 := by
    intro e
    exact h (by rw [Concrete.star,Finset.prod_eq_zero (Finset.mem_univ k) e,zero_mul])
  obtain ⟨u,b⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨d,e⟩ := mul_ne_zero_iff.mp u
  exact ⟨fall_bound (by linarith) d,fall_bound (by linarith) e,
    ((div_pos_iff.mp (Low.rise_pos b)).resolve_right (fun t => (sq_nonneg _).not_gt t.2)).1⟩

lemma near (p : 0 < τ) (q : τ ≤ 1/100) (hl : 0 < l) (k : Fin 6) :
    |‖y k-x‖-l| ≤ l/50 := by
  have a := (h.tests p k).1
  rw [err,← div_pow] at a
  have b := abs_le.mp (Rigid.length_err (div_nonneg (norm_nonneg _) hl.le) a.le)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right q hl.le,
    mul_le_mul_of_nonneg_right b.1 hl.le,mul_le_mul_of_nonneg_right b.2 hl.le,
    div_mul_cancel₀ ‖y k-x‖ hl.ne']

lemma covers (hl : 0 < l) {w : Plane} (m : w ∈ S) (n : w ≠ x)
    (d : ‖w-x‖ ≤ 1.3*l) : w ∈ range y := by
  by_contra e
  have u : rise 1.3 1.34 (‖w-x‖/l) = 0 := by
    have a := (div_le_iff₀ hl).mpr d
    rw [rise,step01,stepFn,ite_eq_right
      (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (by norm_num))),zero_div]
  apply h
  rw [Concrete.star]
  refine mul_eq_zero_of_right _ (tprod_of_exists_eq_zero ⟨(⟨w,m⟩ : S),?_⟩)
  rw [ite_eq_right (show ¬ (w = x ∨ w ∈ range y) from not_or.mpr ⟨n,e⟩)]
  exact u

lemma approx (p : 0 < τ) (q : τ ≤ 1/100) (hl : 0 < l) {θ : ℝ} {k : Fin 6}
    (a : dist (rotP θ (y k-x)) (triPoint l (eu 0)) ≤ l/50) (j : Fin 6) :
    dist (rotP θ (y j-x)) (triPoint l (eu (j-k))) ≤ l/5 := by
  have step (i) : dist (y (i+1)-x) (rot6 (y i-x)) ≤ 3/100*l := by
    have d (v) (e : err l v < 2*τ) : |‖v‖^2-l^2| ≤ (2*τ)*l^2 := by
      rw [err,div_sub_one (by positivity : l^2 ≠ 0),abs_div,abs_of_pos (by positivity : 0 < l^2)]
        at e
      exact ((div_lt_iff₀ (by positivity : 0 < l^2)).mp e).le
    obtain ⟨u,v,w⟩ := h.tests p i
    rw [dist_eq_norm]
    refine (hex_step hl (by positivity) (by linarith : 2*τ ≤ 1/50) (d _ u)
      (d _ (h.tests p (i+1)).1) (by rw [sub_sub_sub_cancel_right]; exact d _ v) w).trans ?_
    nlinarith
  let D := fun m : Fin 6 => dist (rotP θ (y (k+m)-x)) (triPoint l (eu m))
  have b (m : Fin 6) : D (m+1) ≤ D m + 3/100*l := by
    have t : triPoint l (eu (m+1)) = rot6 (triPoint l (eu m)) := by
      rw [triPoint_smul l,triPoint_smul l,map_smul]
      exact congrArg (l • ·) (Rigid.unit_next m)
    unfold D
    rw [← add_assoc k,t,add_comm (dist _ _)]
    refine (dist_triangle _ (rotP θ (rot6 (y (k+m)-x))) _).trans ?_
    rw [(rotP θ).isometry.dist_eq,rotP_rot6,rot6.isometry.dist_eq]
    exact add_le_add (step _) le_rfl
  have bound (m : Fin 6) : D m ≤ l/5 := by
    have d0 : D 0 ≤ l/50 := by simpa [D] using a
    have d1 : D 1 ≤ D 0 + 3/100*l := b 0
    have d2 : D 2 ≤ D 1 + 3/100*l := b 1
    have d3 : D 3 ≤ D 2 + 3/100*l := b 2
    have d4 : D 4 ≤ D 3 + 3/100*l := b 3
    have d5 : D 5 ≤ D 4 + 3/100*l := b 4
    fin_cases m <;> norm_num <;> linarith
  simpa [D] using bound (j-k)

lemma unique (p : 0 < τ) (q : τ ≤ 1/100) (hl : 0 < l)
    (t : Bright S l τ x z) (m : ∀ i, z i ∈ S ∧ z i ≠ x)
    {k : Fin 6} (e : y k = z k) : y = z := by
  obtain ⟨θ,b⟩ := Rigid.turn_to (y k-x) (triPoint l (eu 0))
  have a : dist (rotP θ (y k-x)) (triPoint l (eu 0)) ≤ l/50 :=
    b.le.trans (by rw [Low.norm_scaled hl.le,Rigid.unit_norm,mul_one]; exact h.near p q hl k)
  funext i
  have d := t.near p q hl i
  obtain ⟨j,hj⟩ := h.covers hl (m i).1 (m i).2 (by linarith [(abs_le.mp d).2])
  have u := h.approx p q hl a j
  rw [e] at a
  have w := t.approx p q hl a i
  rw [hj] at u
  suffices j = i by rwa [this] at hj
  by_contra ne
  have c := (dist_triangle_left _ _ _).trans (add_le_add u w)
  rw [dist_eq_norm] at c
  have g := Low.lattice_sep (show l/2 < l by linarith) hl
    (show eu (j-k) ≠ eu (i-k) from fun e => ne (sub_left_inj.mp (Low.eu_inj e)))
  linarith

end Bright
end Orient.Evo.Dyn
