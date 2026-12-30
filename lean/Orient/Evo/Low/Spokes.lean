import Orient.Evo.Low.Infinite

noncomputable section
open Set LJ LJ.Local
open scoped Classical
namespace Orient.Evo.Low
open Concrete Rigid

variable {X : Concrete.Patch} {l θ τ : ℝ}

lemma eu_step (i : Fin 6) : eu (i+1) - eu i = eu (i+2) := by revert i; decide
lemma eu_rev (i : Fin 6) : eu (i+3) = -eu i := by revert i; decide
lemma eu_inj : Function.Injective eu := by
  intro i k
  revert i k
  decide
lemma eu_ne (i : Fin 6) : eu i ≠ 0 := by revert i; decide

lemma long (v : Lattice) (h : v ≠ 0) (ne : ∀ i, v ≠ eu i) :
    1.5 ≤ ‖T v‖ := by
  have d := hd_le_norm_ev v
  unfold ev at d
  rw [triPoint_smul,norm_smul,Real.norm_of_nonneg aLJ_pos.le] at d
  have t : hex v ≠ 1 := fun w => (hex_one.mp w).elim fun i e => ne i e
  have u : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! bad
    exact h (Prod.ext bad.1 bad.2)
  have k : (2:ℝ) ≤ hd v := by
    exact_mod_cast (show 2 ≤ hd v by unfold hd; unfold hex rad at t; omega)
  have s : 1.5 ≤ Real.sqrt 3 := by
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by positivity)
  have w : 1.5 ≤ Real.sqrt 3/2 * hd v := by nlinarith
  apply le_of_mul_le_mul_left _ aLJ_pos
  linarith [mul_le_mul_of_nonneg_left w aLJ_pos.le]

structure RegularNet (X : Concrete.Patch) (l θ τ : ℝ) : Prop where
  length : 0 < l
  small : 0 < τ
  upper : τ ≤ 1/100
  close : Close X l θ τ

namespace RegularNet
variable (s : RegularNet X l θ τ)
include s

lemma bounds (v w : Lattice) :
    (1-τ/100)*l*‖T (v-w)‖ ≤ ‖X v-X w‖ ∧
    ‖X v-X w‖ ≤ (1+τ/100)*l*‖T (v-w)‖ := by
  have e := s.close v w
  rw [dist_eq_norm] at e
  have e := (abs_norm_sub_norm_le _ _).trans e
  rw [LinearIsometryEquiv.norm_map,norm_scaled s.length.le] at e
  constructor <;> linarith [abs_le.mp e]

lemma lower {v w : Lattice} (n : v ≠ w) : 0.99*l ≤ ‖X v-X w‖ := by
  refine le_trans ?_ (s.bounds v w).1
  have d := mul_le_mul_of_nonneg_right s.upper s.length.le
  have a : 0.99*l ≤ (1-τ/100)*l := by linarith [s.length]
  exact a.trans (le_mul_of_one_le_right (by linarith [s.length]) (norm_one _ (sub_ne_zero.mpr n)))

lemma injective : Function.Injective X := by
  intro v w e
  by_contra ne
  have h := s.lower ne
  rw [e,sub_self,norm_zero] at h
  linarith [s.length]

lemma far {v w : Lattice} (n : v ≠ w) (d : ∀ i, v ≠ w+eu i) :
    1.4*l ≤ ‖X v-X w‖ := by
  refine le_trans ?_ (s.bounds v w).1
  have l₀ := s.length
  have a : 0.99*l ≤ (1-τ/100)*l := by nlinarith [s.upper]
  have t := long (v-w) (sub_ne_zero.mpr n) (fun i e => d i (by rw [sub_eq_iff_eq_add.mp e,add_comm]))
  linarith [mul_le_mul a t (by norm_num) (by linarith)]

lemma short {v w : Lattice} (n : v ≠ w) (t : ‖X v-X w‖ < 1.4*l) :
    ∃ i, v = w+eu i := by
  by_contra! d
  exact t.not_ge (s.far n d)

lemma length_err {v w : Lattice} {k : Fin 6} (e : v-w = eu k) :
    err l (X v-X w) ≤ τ/4 := by
  have a := s.bounds v w
  rw [e,unit_norm,mul_one,mul_one] at a
  have ll := s.length
  have q : ‖X v-X w‖/l ∈ Icc (1-τ/100) (1+τ/100) :=
    ⟨(le_div_iff₀ ll).mpr a.1,(div_le_iff₀ ll).mpr a.2⟩
  rw [err,← div_pow,abs_le]
  constructor
  · nlinarith [q.1,s.small,s.upper]
  nlinarith [q.2,s.small,s.upper,div_nonneg (norm_nonneg (X v-X w)) ll.le]

lemma cross (v : Lattice) (i : Fin 6) :
    3/4 ≤ Local.cross (X (v+eu i)-X v) (X (v+eu (i+1))-X v)/l^2 := by
  let U := fun k => X (v+eu k)-X v
  let V := fun k => rotP θ (triPoint l (eu k))
  have d (k) : dist (V k) (U k) ≤ τ/100*l := by
    rw [dist_comm]
    simpa only [U,V,add_sub_cancel_left,unit_norm,mul_one] using s.close (v+eu k) v
  have z (k) : ‖V k‖ = l := by
    unfold V
    rw [LinearIsometryEquiv.norm_map,norm_scaled s.length.le,unit_norm,mul_one]
  have y : ‖U i‖ ≤ 2*l := by
    have u := (s.bounds (v+eu i) v).2
    rw [add_sub_cancel_left,unit_norm,mul_one] at u
    exact u.trans (by nlinarith [s.length,s.upper])
  have t := cross_change (V i) (V (i+1)) (U i) (U (i+1))
  have c : Local.cross (V i) (V (i+1)) = Real.sqrt 3/2*l^2 := by
    unfold V
    rw [rot_cross]
    fin_cases i <;> norm_num [eu,Local.cross,triPoint,Fin.add_def] <;> ring
  rw [c,z] at t
  have l₀ := s.length
  have u : 1.6 ≤ Real.sqrt 3 := by
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < l^2)).mpr
  change _ ≤ Local.cross (U i) (U (i+1))
  linarith [mul_le_mul_of_nonneg_right u (sq_nonneg l),
    mul_le_mul_of_nonneg_right s.upper (sq_nonneg l),
    mul_le_mul_of_nonneg_right (d i) l₀.le,
    mul_le_mul y (d (i+1)) dist_nonneg (by positivity),sq_nonneg l]

end RegularNet
end Orient.Evo.Low
