import Orient.Rec.Fibre.Tree
import Orient.Rec.NearCells

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

lemma valid_cell {a : Params} {M : ℕ} {K : Finset Plane} (m : Q ∈ leaves a M p K) :
    Q.1 ≤ Nat.clog 2 M ∧ Q.2.1 < 2^Q.1 ∧ Q.2.2 < 2^Q.1 := by
  obtain ⟨l,hl,h⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp m).1
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := Finset.mem_image.mp h
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hl),Finset.mem_range.mp
    (Finset.mem_product.mp hi).1,Finset.mem_range.mp (Finset.mem_product.mp hi).2⟩

lemma centre_index (p : Period) (Q : Cell) :
    Record.cellIndex p (2^Q.1) (ctr p Q) = ((Q.2.1:ℤ),(Q.2.2:ℤ)) := by
  have hl := p.pos
  have t (n : ℕ) : ⌊((2^Q.1:ℕ):ℝ)*(((n:ℝ)+1/2)/2^Q.1*p.L)/p.L⌋ = n := by
    push_cast
    rw [show (2:ℝ)^Q.1*(((n:ℝ)+1/2)/2^Q.1*p.L)/p.L = n+1/2 by field_simp]
    exact Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  change (⌊((2^Q.1:ℕ):ℝ)*p.u (ctr p Q)/p.L⌋,⌊((2^Q.1:ℕ):ℝ)*p.v (ctr p Q)/p.L⌋) = _
  rw [(ctr_coords _ _).1,(ctr_coords _ _).2,t,t]

lemma centre_domain {a : Params} {M : ℕ} {K : Finset Plane} (m : Q ∈ leaves a M p K) :
    ctr p Q ∈ p.domain := by
  obtain ⟨_,e,t⟩ := valid_cell m
  rw [p.mem_iff,(ctr_coords _ _).1,(ctr_coords _ _).2,
    mul_div_cancel_right₀ _ p.pos.ne',mul_div_cancel_right₀ _ p.pos.ne']
  have u (n : ℕ) (h : n < 2^Q.1) : ((n:ℝ)+1/2)/2^Q.1 ∈ Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr
      (by linarith [show (n:ℝ)+1 ≤ 2^Q.1 by exact_mod_cast h])⟩
  exact ⟨u _ e,u _ t⟩

lemma parent_distance (p : Period) (l i j : ℕ) :
    ‖ctr p (l+1,i,j)-ctr p (l,i/2,j/2)‖ ≤ p.L/2^l := by
  have t (n : ℕ) :
      |((n:ℝ)+1/2)/2^(l+1)*p.L-(((n/2:ℕ):ℝ)+1/2)/2^l*p.L| ≤ (p.L/2^l)/2 := by
    have h : ((n/2:ℕ):ℝ)*2 ≤ n := by exact_mod_cast (show n/2*2 ≤ n by omega)
    have e : (n:ℝ) ≤ ((n/2:ℕ):ℝ)*2+1 := by exact_mod_cast (show n ≤ n/2*2+1 by omega)
    have hl := p.pos
    rw [abs_le,pow_succ]
    constructor <;> field_simp <;> linarith
  refine (p.norm_uv _).trans ?_
  rw [(p.uv_sub _ _).1,(p.uv_sub _ _).2,(ctr_coords _ _).1,(ctr_coords _ _).1,
    (ctr_coords _ _).2,(ctr_coords _ _).2]
  exact (add_le_add (t i) (t j)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
lemma leaf_pin (hx : r.admissible j p X) (m : Q ∈ leaves r.a (r.a.M j) p (fixed r j p X)) :
    ∃ y ∈ fixed r j p X, sepDist p (ctr p Q) y < 131*width p Q := by
  rcases Q with ⟨_|l,i,k⟩
  · obtain ⟨y,hy⟩ := fixed_nonempty hx
    exact ⟨_,hy,(diameter _ _ _).trans_lt (by simp [width]; linarith [p.pos])⟩
  have t := (Finset.mem_filter.mp m).2.2 l (Nat.lt_succ_self l)
  let q : Cell := (l,i/2,k/2)
  have e : ¬stop r.a (r.a.M j) p (fixed r j p X) q := by simpa [q] using t
  have bad := (not_or.mp e).2
  push Not at bad
  obtain ⟨y,hy,he⟩ := bad
  let z := liftAt p (ctr p q) y
  have close : sepDist p y (ctr p q) ≤ 64*(p.L/2^l) := by
    have a := p.sep_le_norm z (ctr p q)
    rw [← p.sep_wrap z _,show p.wrap z = y from (lift_spec hx (fixed_subset hy) _).1] at a
    rw [← p.sep_wrap y _,p.wrap_eq (fixed_domain hx hy)]
    apply a.trans
    apply (norm_gauge p _).trans
    rw [mul_div_assoc] at he
    change Code.gauge p (z-ctr p q) ≤ 32*(p.L/2^l) at he
    linarith
  refine ⟨_,hy,(p.sep_triangle _ (ctr p q) _).trans_lt ?_⟩
  rw [p.sep_symm (ctr p q) y]
  have v := (p.sep_le_norm _ _).trans (parent_distance p l i k)
  refine (add_le_add v close).trans_lt ?_
  have pos := div_pos p.pos (show (0:ℝ) < 2^l by positivity)
  change _ < 131*(p.L/2^(l+1))
  rw [pow_succ,show p.L/(2^l*2) = p.L/2^l/2 by ring]
  linarith

def ringAt (R l : ℕ) (w : Lattice) :=
  let I := Finset.Icc (-(2*R+1:ℤ)) (2*R+1)
  (I ×ˢ I).image fun a => ((w.1+a.1)%(2^l:ℕ),(w.2+a.2)%(2^l:ℕ))

abbrev nextTo := ringAt 131

lemma in_ring {R : ℕ} {z : Plane} (m : ctr p Q ∈ p.domain)
    (d : sepDist p (ctr p Q) z < R*width p Q) :
    Record.cellIndex p (2^Q.1) (ctr p Q) ∈ ringAt R Q.1 (Record.cellIndex p (2^Q.1) z) := by
  exact close_index_radius (R := R) (k := 2^Q.1) (by positivity) m (by simpa [width] using d)

def envRadius (R : ℕ) (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (treeData r j p X).biUnion fun t =>
    (t.2.biUnion (ringAt R t.1)).image fun i => (t.1,i.1.toNat,i.2.toNat)

abbrev envelope := envRadius 131

lemma leaves_sub_env (hx : r.admissible j p X) (R : ℕ) (hR : 131 ≤ (R:ℝ)) :
    leaves r.a (r.a.M j) p (fixed r j p X) ⊆ envRadius R r j p X := by
  intro Q m
  obtain ⟨y,hy,d⟩ := leaf_pin hx m
  have distance : sepDist p (ctr p Q) y < (R:ℝ)*width p Q :=
    d.trans_le (mul_le_mul_of_nonneg_right hR (width_pos _ _).le)
  have t := in_ring (R := R) (centre_domain m) distance
  refine Finset.mem_biUnion.mpr ⟨(Q.1,layer p (fixed r j p X) Q.1),
    Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le (valid_cell m).1),rfl⟩,
    Finset.mem_image.mpr ⟨_,Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_image_of_mem (Record.cellIndex p (2^Q.1)) hy,t⟩,?_⟩⟩
  rw [centre_index]; simp

lemma leaves_sub (hx : r.admissible j p X) :
    leaves r.a (r.a.M j) p (fixed r j p X) ⊆ envelope r j p X :=
  leaves_sub_env hx 131 (by norm_num)

lemma envelope_bound (r : Run) (j : ℕ) (p : Period) (X : Cloud) (γ : ℝ) :
    (envelope r j p X).card ≤ 527^2*(encode r γ j p X).occupied p (r.a.M j) := by
  apply Finset.card_biUnion_le.trans
  rw [treeData,Finset.sum_image (by intro i hi j hj e; exact congrArg Prod.fst e),
    Record.occupied,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
  have b (w : Lattice) : (nextTo i w).card ≤ 527^2 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Int.card_Icc]; norm_num
  apply (Finset.sum_le_sum (fun w _ => b w)).trans
  rw [Finset.sum_const,smul_eq_mul,mul_comm]
  exact le_rfl

end Orient.Rec.Fibre
