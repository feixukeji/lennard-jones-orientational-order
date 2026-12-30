import Orient.Rec.Fibre.Unmarked

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell} {x : Plane}

def width (p : Period) (Q : Cell) := p.L/2^Q.1

lemma width_pos (p : Period) (Q : Cell) : 0 < width p Q :=
  div_pos p.pos (by positivity)

lemma outside (_hx : r.admissible j p X) (reg : Code.Regular r j p X Q)
    {y} (hy : y ∈ fixed r j p X) : 24*width p Q ≤ sepDist p y (ctr p Q) := by
  have st := (Finset.mem_filter.mp reg.1).2.1.resolve_left reg.2.not_gt
  apply le_ciInf
  intro i
  have e := ((st y hy).trans_le (nearest _ _ _ i)).trans_le (gauge_bound _ _)
  rw [add_sub_right_comm,mul_div_assoc] at e
  unfold width
  linarith

lemma width_small (hx : r.admissible j p X) (reg : Code.Regular r j p X Q) :
    12*width p Q ≤ p.L := by
  obtain ⟨_,hy⟩ := fixed_nonempty hx
  linarith [(outside hx reg hy).trans (diameter _ _ _)]

lemma leaf_slice (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (reg : Code.Regular r j p X Q) (m : x ∈ localSet p Q (support p X)) :
    Slice (support p X) (localSet p Q (support p X)) (r.spacing j) (r.a.tol j)
      (Code.atlas r j p Q X) := by
  have u := prediction_ok pr reg ⟨_,m⟩
  have d := R.frozen hx 0
  refine ⟨spacing_pos hx,by linarith [d.hi,d.small],fun y hy => ?_,u.1,u.2.2.2.1,u.2.2.2.2⟩
  apply regular_good (Q := Q) hx ((Finset.mem_filter.mp reg.1).2.1.resolve_left reg.2.not_gt) hy.1
  have b := (norm_gauge _ _).trans (mul_le_mul_of_nonneg_left hy.2 (by norm_num : (0:ℝ) ≤ 2))
  have e := width_pos p Q
  unfold width at e
  rw [mul_div_assoc] at b ⊢
  linarith

lemma side_le (M : ℕ) (Q : Cell) : side M Q ≤ M :=
  div_le_self (by positivity) (one_le_pow₀ (by norm_num))

lemma interior_mem {k} (hx : r.admissible j p X) (cap : 1000*(2:ℝ)^k ≤ side (r.a.M j) Q)
    (nearby : ‖x-ctr p Q‖ ≤ 2*width p Q) {y} (hy : y ∈ support p X)
    (d : ‖y-x‖ ≤ 1.3*r.spacing j*(4*((2^k:ℕ):ℝ)+1)) :
    y ∈ localSet p Q (support p X) := by
  have l := spacing_pos hx
  have w := mul_le_mul_of_nonneg_right cap l.le
  rw [side_eq hx.1 Q] at w
  push_cast at d
  have t := (norm_sub_le_norm_sub_add_norm_sub y x (ctr p Q)).trans (add_le_add d nearby)
  have g := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)) l.le
  refine ⟨hy,(gauge_bound _ _).trans ?_⟩
  unfold width at *
  rw [mul_div_assoc]
  linarith

lemma remote_of_leaf {k} (hx : r.admissible j p X) (reg : Code.Regular r j p X Q)
    (cap : 1000*(2:ℝ)^k ≤ side (r.a.M j) Q) (nearby : ‖x-ctr p Q‖ ≤ 2*width p Q) :
    Remote r j p X x k := by
  have l := spacing_pos hx
  have w := mul_le_mul_of_nonneg_right cap l.le
  rw [side_eq hx.1 Q] at w
  have a : (0:ℝ) < 2^k*r.spacing j := by positivity
  constructor
  · have e : (0:ℝ) < 2^k := by positivity
    exact_mod_cast (show 100*(2:ℝ)^k ≤ r.a.M j by linarith [side_le (r.a.M j) Q])
  intro y hy
  have b := (outside hx reg hy).trans (p.sep_triangle _ x _)
  rw [p.sep_symm y x] at b
  unfold width at *
  linarith [(p.sep_le_norm _ _).trans nearby]

lemma local_mem (_hx : r.admissible j p X) (hm : x ∈ support p X)
    (d : ‖x-ctr p Q‖ ≤ 2*width p Q) : x ∈ localSet p Q (support p X) := by
  have w := width_pos p Q
  unfold width at *
  exact ⟨hm,(gauge_bound _ _).trans (by rw [mul_div_assoc]; linarith)⟩

lemma leaf_quiet (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (reg : Code.Regular r j p X Q) {k} (cap : 1000*(2:ℝ)^k ≤ side (r.a.M j) Q)
    (hm : x ∈ support p X) (d : ‖x-ctr p Q‖ ≤ 2*width p Q)
    {P : Patch} (a : Fin 6)
    (spec : ∀ i ∈ ball (4*2^k), P i ∈ localSet p Q (support p X) ∧
      Code.atlas r j p Q X (P i) =
        Code.atlas r j p Q X x + turn a false i) : Quiet r.a.b k P := by
  have m := local_mem hx hm d
  have sl := leaf_slice R hx pr reg m
  have fr := R.frozen hx k
  obtain ⟨_,V,mem,fac,idx⟩ := sl.gate m (fun _ hy e => interior_mem hx cap d hy e) fr
  have f := frame_of_factor fr.positive fr.tau fr.small mem (by rw [fac]; norm_num)
  have t := quiet_turn (remote_quiet R hx hm (remote_of_leaf hx reg cap d) f mem.1) a
  have eq (i) (hi : i ∈ ball (4*2^k)) : P i = (V ∘ turn a false) i + (0:Plane) := by
    have w := idx _ ((turn_mem a false).mpr (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hi))))
    rw [add_zero]
    exact sl.inj (spec _ hi).1 w.1 ((spec _ hi).2.trans w.2.1.symm)
  intro g hg
  rw [test_shift (one_le_pow₀ (by decide)) eq hg]
  exact t _ hg

def Indexed (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell)
    (P : Patch) (n : ℕ) (a : Fin 6) :=
  ∀ i ∈ ball (4*2^n+1), P i ∈ localSet p Q (support p X) ∧
    Code.atlas r j p Q X (P i) =
      Code.atlas r j p Q X (P 0) + turn a false i

lemma leaf_accurate (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (reg : Code.Regular r j p X Q) {n} (cap : 1000*(2:ℝ)^n ≤ side (r.a.M j) Q)
    {P : Patch} (a : Fin 6) (idx : Indexed r j p X Q P n a)
    (d : ∀ i ∈ ball (4*2^n+1), ‖P i-ctr p Q‖ ≤ 2*width p Q) : Accurate r.a.b n P := by
  have b (k) (hk : k ≤ n) : 1000*(2:ℝ)^k ≤ side (r.a.M j) Q :=
    le_trans (by gcongr; norm_num) cap
  constructor
  · intro k hk
    apply leaf_quiet R hx pr reg (b k hk) (idx _ (zero_mem _)).1.1 (d _ (zero_mem _)) a
    intro i hi
    have u := in_ball.mp hi
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact idx i (in_ball.mpr (by omega))
  have u : (0,1) ∈ ball (4*2^n+1) := in_ball.mpr (by change 1 ≤ 4*2^n+1; omega)
  apply leaf_quiet R hx pr reg (b _ (Nat.zero_le _)) (idx _ u).1.1 (d _ u) a
  intro i hi
  have w : (0,1)+i ∈ ball (4*2^n+1) := by
    apply in_ball.mpr
    refine (hex_add _ _).trans ?_
    have := in_ball.mp hi
    have e : hex (0,1) = 1 := by decide
    have v := Nat.one_le_pow n 2 (by decide)
    norm_num at this
    omega
  exact ⟨(idx _ w).1,by rw [(idx _ w).2,(idx _ u).2,turn_add,add_assoc]⟩

end Orient.Rec.Fibre
