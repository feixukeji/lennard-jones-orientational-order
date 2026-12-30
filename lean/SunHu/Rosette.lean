import SunHu.StarOrbit

/-! Six distinct directions and propagation of a chosen starting
spoke. No global choice of lattice axes is made. -/
open LJ LJ.Local Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Rigid

theorem plus_long (u : Plane) : ‖u‖ ≤ ‖rot6 u+u‖ := by
  have a : cross u u = 0 := by unfold cross; ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_comm,inner_rot6,real_inner_self_eq_norm_sq,a,rot6.norm_map]
  linarith [sq_nonneg ‖u‖]

theorem turn_gap (i : Fin 6) (e : i ≠ 0) (x : Plane) : ‖x‖ ≤ ‖turn i x-x‖ := by
  fin_cases i
  · exact (e rfl).elim
  · change ‖x‖ ≤ ‖rot6 x-x‖
    rw [←rot6_rot6,rot6.norm_map,rot6.norm_map]
  · change ‖x‖ ≤ ‖rot6 (rot6 x)-x‖
    have t := plus_long (rot6 (rot6 x))
    rw [rot6_pow3,rot6.norm_map,rot6.norm_map,add_comm (-x),←sub_eq_add_neg] at t
    exact t
  · change ‖x‖ ≤ ‖rp 3 x-x‖
    rw [rp_add_three,rp,show -x-x=-(x+x) by abel,norm_neg,←two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two]
    linarith [norm_nonneg x]
  · change ‖x‖ ≤ ‖rp 4 x-x‖
    rw [rp_add_three,rp,rp,show -rot6 x-x=-(rot6 x+x) by abel,norm_neg]
    exact plus_long x
  · change ‖x‖ ≤ ‖rp 5 x-x‖
    rw [rp_add_three,rp,rp,rp,rot6_rot6,show -(rot6 x-x)-x = -rot6 x by abel,norm_neg,rot6.norm_map]

theorem turn_sep {i j : Fin 6} (h : i ≠ j) (x : Plane) :
    ‖x‖ ≤ ‖turn i x-turn j x‖ := by
  have a := turn_gap (i-j) (sub_ne_zero.mpr h) (turn j x)
  rwa [←turn_plus,add_sub_cancel,turn_norm] at a

structure Rosette (l q : ℝ) (s : Finset Plane) where
  v : Fin 6 → Plane
  small : q ≤ 1/1000
  pos : 0 < l
  card : s.card = 6
  sep : separated s l
  mem : ∀ k, v k ∈ s
  len : ∀ k, lengthOK l q (v k)
  follow : ∀ k, ‖v (k+1)-rot6 (v k)‖ ≤ 2*q*l

namespace Rosette
variable {l q : ℝ} {s : Finset Plane} (r : Rosette l q s)

theorem exists_of (p : 0 < l) (b : q ≤ 1/1000) (h : regular l q s) (a : separated s l) :
    Nonempty (Rosette l q s) := by
  have c : s.card = 6 := by exact_mod_cast h.1
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨v,_,m,t⟩ := orbit p b h a x hx
  exact ⟨⟨v,b,p,c,a,m,fun k => (h.2 _ (m k)).1,t⟩⟩

open scoped Fin.CommRing in
theorem close (k i : Fin 6) : ‖r.v (i+k)-turn k (r.v i)‖ ≤ 10*q*l := by
  have p := r.pos
  have e := (show 0 ≤ q from (abs_nonneg _).trans (r.len i))
  have h (n : ℕ) : ‖r.v (i+(n:Fin 6))-turn (n:Fin 6) (r.v i)‖ ≤ n*(2*q*l) := by
    induction n with
    | zero => simp only [Nat.cast_zero,add_zero,zero_mul];change ‖r.v i-r.v i‖ ≤ 0;simp
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,←add_assoc,turn_next]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (rot6 (r.v (i+n))) _).trans
      rw [←map_sub,rot6.norm_map]
      linarith [r.follow (i+n)]
  have a : ((k.val:ℕ):Fin 6) = k := by simp
  have t := h k.val
  rw [a] at t
  have b : (k.val:ℝ) ≤ 5 := by exact_mod_cast (show k.val ≤ 5 by omega)
  linarith [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 2*q*l)]

theorem sizes (k) : 0.98*l ≤ ‖r.v k‖ ∧ ‖r.v k‖ ≤ 1.02*l :=
  length_range r.pos (r.small.trans (by norm_num)) (r.len k)

theorem injective : Function.Injective r.v := by
  intro i j e
  by_contra d
  have t := turn_sep d (r.v 0)
  have a := r.close i 0
  have b := r.close j 0
  rw [zero_add,e,norm_sub_rev] at a
  rw [zero_add] at b
  linarith [norm_sub_le_norm_sub_add_norm_sub (turn i (r.v 0)) (r.v j) (turn j (r.v 0)),
    (r.sizes 0).1,mul_le_mul_of_nonneg_right r.small r.pos.le,r.pos]

theorem cover (x) (hx : x ∈ s) : ∃ k, r.v k = x := by
  have h : univ.image r.v = s := by
    apply eq_of_subset_of_card_le
    · intro y h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact r.mem _
    rw [card_image_of_injective _ r.injective,card_univ,Fintype.card_fin,r.card]
  rw [←h] at hx
  exact (mem_image.mp hx).imp fun _ t => t.2

end Rosette
end SunHu.Rigid

