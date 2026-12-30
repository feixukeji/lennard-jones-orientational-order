import Orient.Rec.Fibre.LeafCount

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

def limit (a : Params) := Gen.spacing a.w.m a.w.n
def gridSize (a : Params) := ⌈2*Code.threshold a*limit a/prec a⌉₊+1
def grid (a : Params) := Concrete.box (gridSize a)

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

lemma Ready.spacing (R : Ready r j) : r.spacing j ≤ limit r.a :=
  Exp.ell_le (hn _) r.a.w.hm (R.valid.2.2.2.1.le.trans (R.spaced.1 j le_rfl).1.1)

lemma Ready.threshold (R : Ready r j) : 10000 ≤ Code.threshold r.a := by
  unfold Code.threshold; linarith [R.int.1]

lemma round_bounded {d M : ℝ} (hd : 0 < d) {z : Plane} (h : ‖z‖ ≤ M) :
    Code.round d z ∈ Concrete.box (⌈M/d⌉₊+1) := by
  have l (i : Fin 2) : ⌊z i/d⌋ ∈ Finset.Icc (-((⌈M/d⌉₊+1:ℕ):ℤ)) (⌈M/d⌉₊+1:ℕ) := by
    have a := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at a
    have b : |z i/d| ≤ ⌈M/d⌉₊ := by
      rw [abs_div,abs_of_pos hd]
      exact (div_le_div_of_nonneg_right (a.trans h) hd.le).trans (Nat.le_ceil _)
    have lo : -(⌈M/d⌉₊+1:ℝ) ≤ ⌊z i/d⌋ := by linarith [Int.lt_floor_add_one (z i/d),(abs_le.mp b).1]
    have hi : (⌊z i/d⌋:ℝ) ≤ (⌈M/d⌉₊+1:ℝ) := by linarith [Int.floor_le (z i/d),(abs_le.mp b).2]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
  exact Finset.mem_product.mpr ⟨l 0,l 1⟩

lemma leaf_lower {a : Params} {K : Finset Plane} {M : ℕ} (m : Q ∈ leaves a M p K)
    (h : 0 < Q.1) : Code.threshold a ≤ 2*side M Q := by
  have t := (not_or.mp ((Finset.mem_filter.mp m).2.2 (Q.1-1) (by omega))).1
  apply (le_of_not_gt t).trans_eq
  simp only [side]
  rw [show (2:ℝ)^Q.1 = 2^(Q.1-1)*2 by rw [← pow_succ,Nat.sub_add_cancel h]]
  field_simp

lemma small_level {a : Params} {K : Finset Plane} {M : ℕ} {T : Cell} (m : Q ∈ leaves a M p K)
    (n : T ∈ leaves a M p K) (s : side M Q < Code.threshold a)
    (t : side M T < Code.threshold a) : Q.1 = T.1 := by
  have e (Q T : Cell) (n : T ∈ leaves a M p K) (s : side M Q < Code.threshold a)
      (lt : Q.1 < T.1) : False := by
    have h := leaf_lower n (by omega)
    have a : 2*(2:ℝ)^Q.1 ≤ 2^T.1 := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) lt
    apply s.not_ge
    refine h.trans ?_
    rw [side,side,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) M)]
  exact le_antisymm (le_of_not_gt (e _ _ m t)) (le_of_not_gt (e _ _ n s))

lemma small_grid (R : Ready r j) (hx : r.admissible j p X) (hp : 0 < prec r.a)
    (s : side (r.a.M j) Q < Code.threshold r.a) {v x} (h : (v,x) ∈ candidates r j p X Q) :
    v ∈ grid r.a ∧ ‖x-ctr p Q‖ ≤ 2*width p Q := by
  unfold candidates at h
  dsimp only at h
  rw [ite_eq_left s] at h
  obtain ⟨z,m,e⟩ := Finset.mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨u,idx⟩ := Finset.mem_filter.mp m
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp u
  rw [(lift_spec hx hy _).1] at idx
  have dist : ‖liftAt p (ctr p Q) y-ctr p Q‖ ≤ width p Q := by
    have he : gauge p (y-ctr p Q) ≤ width p Q/2 := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      have dom := (hx.2.2.2.1 _ ha).1
      have e := (addr_idx dom Q.1).symm.trans idx
      have eq : addr p a.1 Q.1 = Q := Prod.ext rfl (Prod.ext
        (Int.ofNat_inj.mp (Prod.mk.inj e).1) (Int.ofNat_inj.mp (Prod.mk.inj e).2))
      have t := inside_addr dom Q.1
      rw [eq] at t
      exact t
    have b := nearest p y (ctr p Q) 0
    rw [p.shift_zero,add_zero] at b
    exact (norm_gauge p _).trans (by linarith)
  have u := width_pos p Q
  refine ⟨round_bounded hp (M := 2*Code.threshold r.a*limit r.a) (dist.trans ?_),by linarith⟩
  rw [show width p Q = _ from (side_eq hx.1 Q).symm]
  have l := spacing_pos hx
  exact mul_le_mul (by linarith [R.threshold]) R.spacing l.le (by linarith [R.threshold])

lemma tiny_near_pin (R : Ready r j) (hx : r.admissible j p X)
    (m : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X))
    {v x y} (h : (v,x) ∈ candidates r j p X Q)
    (hy : y ∈ fixed r j p X) (e : sepDist p (p.wrap x) y ≤ 3*r.spacing j) :
    side (r.a.M j) Q < Code.threshold r.a := by
  by_contra! t
  have reg : Code.Regular r j p X Q := ⟨m,t⟩
  have b := (candidate_index reg h).1.2
  rw [mul_div_assoc] at b
  have u := (norm_gauge p _).trans (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))
  have w := (outside hx reg hy).trans (p.sep_triangle _ (p.wrap x) _)
  rw [p.sep_symm y _,← p.wrap_eq (centre_domain m),p.sep_wrap x] at w
  have l := spacing_pos hx
  have f := mul_le_mul_of_nonneg_right (R.threshold.trans t) l.le
  rw [side_eq hx.1] at f
  unfold width at w
  linarith [(p.sep_le_norm _ _).trans u]

lemma ring_card (R l : ℕ) (w : Lattice) : (ringAt R l w).card ≤ (4*R+3)^2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Int.card_Icc,pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

lemma level_near {a : Params} {M : ℕ} {K : Finset Plane}
    (L : Finset Cell) (sub : L ⊆ leaves a M p K) (z : Plane) (R : ℕ)
    (h : ∀ Q ∈ L, sepDist p (ctr p Q) z < R*width p Q)
    {l} (e : ∀ Q ∈ L, Q.1 = l) : L.card ≤ (4*R+3)^2 := by
  refine (Finset.card_le_card_of_injOn (fun Q => Record.cellIndex p (2^l) (ctr p Q))
    ?_ ?_).trans (ring_card R l (Record.cellIndex p (2^l) z))
  · intro Q m
    rw [← e Q m]
    exact in_ring (centre_domain (sub m)) (h _ m)
  intro Q m T n t
  have b (Q) (m : Q ∈ L) : Record.cellIndex p (2^l) (ctr p Q) = ((Q.2.1:ℤ),(Q.2.2:ℤ)) := by
    rw [← e Q m,centre_index]
  dsimp only at t
  rw [b Q m,b T n] at t
  exact Prod.ext ((e _ m).trans (e _ n).symm) (Prod.ext
    (Int.ofNat_inj.mp (Prod.mk.inj t).1) (Int.ofNat_inj.mp (Prod.mk.inj t).2))

end Orient.Rec.Fibre
