import SunHu.Neighbors

/-! Produce an oriented six-tuple from an unlabelled star. -/
open LJ LJ.Local Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Rigid

variable {l q : ℝ} {s : Finset Plane}

def separated (s : Finset Plane) (l : ℝ) :=
  ∀ u ∈ s, ∀ v ∈ s, ‖u-v‖ < 0.9*l → u=v

theorem step (p : 0 < l) (b : q ≤ 1/50) (h : regular l q s) (sep : separated s l)
    (u) (m : u ∈ s) : ∃ v ∈ s, ‖v-rot6 u‖ ≤ 2*q*l := by
  obtain ⟨v,hv,w,hw,d,a,c⟩ := neighbours h m
  have q0 : 0 ≤ q := (abs_nonneg _).trans (h.2 _ m).1
  have u₁ := (h.2 _ m).1
  have v₁ := (h.2 _ hv).1
  have w₁ := (h.2 _ hw).1
  have near (x) (e : lengthOK l q x) (t : lengthOK l q (x-u))
      (y : 0 < cross u x) : ‖x - rot6 u‖ ≤ 2*q*l := by
    apply (hex_step p q0 b (squared p u₁) (squared p e) (squared p t) y).trans
    linarith [mul_nonneg q0 p.le]
  have prev (x) (e : lengthOK l q x) (t : lengthOK l q (x-u))
      (y : cross u x < 0) : ‖u - rot6 x‖ ≤ 2*q*l := by
    have g := squared p t
    rw [norm_sub_rev] at g
    have j : 0 < cross x u := by unfold cross at *; linarith
    apply (hex_step p q0 b (squared p e) (squared p u₁) g j).trans
    linarith [mul_nonneg q0 p.le]
  rcases (nonflat p b u₁ v₁ a).lt_or_gt with j|j
  · rcases (nonflat p b u₁ w₁ c).lt_or_gt with k|k
    · exfalso
      apply d (sep _ hv _ hw ?_)
      rw [←rot6.norm_map (v-w),map_sub]
      have z := norm_sub_le_norm_sub_add_norm_sub (rot6 v) u (rot6 w)
      rw [norm_sub_rev (rot6 v) u] at z
      linarith [prev v v₁ a j,prev w w₁ c k,mul_le_mul_of_nonneg_right b p.le]
    · exact ⟨w,hw,near w w₁ c k⟩
  · exact ⟨v,hv,near v v₁ a j⟩

def turn (k : Fin 6) (v : Plane) := rp k.val v

theorem turn_next (k : Fin 6) (v : Plane) : turn (k+1) v = rot6 (turn k v) := by
  fin_cases k <;> try rfl
  change v = rp 6 v
  rw [rp_add_three,rp_add_three,rp,neg_neg]

theorem turn_norm (k : Fin 6) (v : Plane) : ‖turn k v‖ = ‖v‖ := norm_rp _ _
theorem turn_sub (k : Fin 6) (v w : Plane) : turn k (v-w) = turn k v-turn k w := rp_sub _ _ _
theorem turn_opp (k : Fin 6) (v : Plane) : turn (k+3) v = -turn k v := by
  rw [show k+3 = k+1+1+1 by omega,turn_next,turn_next,turn_next,rot6_pow3]
theorem turn_two (k : Fin 6) (v : Plane) : turn (k+2) v = turn (k+1) v-turn k v := by
  rw [show k+2 = k+1+1 by omega,turn_next,turn_next,rot6_rot6]

theorem turn_plus (i j : Fin 6) (v : Plane) :
    turn (i+j) v = turn j (turn i v) := by
  fin_cases j
  · exact congrArg (fun a => turn a v) (add_zero i)
  · exact turn_next _ _
  · change turn (i+2) v = rot6 (rot6 (turn i v))
    rw [turn_two,turn_next,rot6_rot6]
  · change turn (i+3) v = rp 3 _
    rw [turn_opp,rp_add_three,rp]
  · change turn (i+4) v = rot6 (turn 3 (turn i v))
    rw [show i+4=i+3+1 by omega,turn_next,turn_opp]
    change _ = rot6 (rp 3 _)
    rw [rp_add_three,rp]
  · change turn (i+5) v = rot6 (rot6 (turn 3 (turn i v)))
    rw [show i+5=i+3+1+1 by omega,turn_next,turn_next,turn_opp]
    change _ = rot6 (rot6 (rp 3 _))
    rw [rp_add_three,rp]

theorem orbit (p : 0 < l) (b : q ≤ 1/1000) (h : regular l q s) (sep : separated s l)
    (u) (m : u ∈ s) :
    ∃ ν : Fin 6 → Plane, ν 0 = u ∧ (∀ k, ν k ∈ s) ∧
      ∀ k, ‖ν (k+1) - rot6 (ν k)‖ ≤ 2*q*l := by
  have qb : q ≤ 1/50 := by linarith
  choose f hf using fun v : s => step p qb h sep v.val v.property
  let F : s → s := fun x => ⟨f x,(hf x).1⟩
  let a (n : ℕ) := F^[n] (⟨u,m⟩ : s)
  have t (n) : ‖(a (n+1)).val-rot6 (a n).val‖ ≤ 2*q*l := by
    unfold a
    rw [Function.iterate_succ_apply']
    exact (hf _).2
  have close (n : ℕ) : ‖(a n).val - rp n u‖ ≤ n*(2*q*l) := by
    induction n with
    | zero => change ‖u-u‖ ≤ _; simp
    | succ n ih =>
      rw [rp,Nat.cast_succ]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (rot6 (a n).val) _).trans
      rw [←map_sub,rot6.norm_map]
      linarith [t n]
  have ret : (a 6).val = u := by
    apply sep _ (a 6).2 _ m
    have w := close 6
    rw [rp_add_three,rp_add_three,rp,neg_neg] at w
    norm_num at w
    linarith [mul_le_mul_of_nonneg_right b p.le]
  refine ⟨fun k => (a k.val).val,rfl,fun _ => (a _).2,?_⟩
  intro k
  dsimp only
  by_cases e : k.val = 5
  · have i : (k+1).val = 0 := by omega
    rw [i,e]
    have y := t 5
    rw [show 5+1 = 6 by rfl,ret] at y
    exact y
  · rw [show (k+1).val = k.val+1 by omega]
    exact t _

end SunHu.Rigid

