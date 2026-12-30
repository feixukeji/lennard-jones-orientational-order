import Orient.Evo.Low.Window
import Orient.Evo.Low.Pairs

noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

lemma red_inj {M : ℕ} [NeZero M] {D : ℝ} (t : 0 < D) (h : 8*D ≤ M) :
    InjOn (red M) ↑(insert 0 (offsets D)) := by
  have m (v : Lattice) (hv : v ∈ insert 0 (offsets D)) : ‖Rigid.T v‖ ≤ D := by
    rcases Finset.mem_insert.mp hv with rfl|a
    · rw [Rigid.T,show triPoint 1 0 = 0 by ext i; fin_cases i <;> simp [triPoint],norm_zero]
      exact t.le
    exact (mem_offsets.mp a).2
  intro v hv w hw eq
  obtain ⟨a,ha⟩ := decompose (M := M) v
  obtain ⟨b,hb⟩ := decompose (M := M) w
  rw [eq] at ha
  have d : v-w = M • (a-b) := by
    conv_lhs => rw [hb,ha]
    rw [add_sub_add_left_eq_sub,smul_sub]
  by_contra ne
  have n : a-b ≠ 0 := fun e => ne (sub_eq_zero.mp (by rw [d,e,smul_zero]))
  have q := (norm_sub_le _ _).trans (add_le_add (m v hv) (m w hw))
  unfold Rigid.T at q
  rw [triPoint_sub,d,← natCast_zsmul,point_zsmul,natCast_zsmul,
    ← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast] at q
  linarith [mul_le_mul_of_nonneg_left (norm_one _ n) (Nat.cast_nonneg (α := ℝ) M)]

lemma wrap_translate (p : Period) (x : Plane) (v : Lattice) :
    p.wrap (x+p.shift v) = p.wrap x := by
  obtain ⟨w,e⟩ := (p.wrap_spec x).2
  have t : x+p.shift v = p.wrap x + p.shift (w+v) := by
    have d : p.shift (w+v) = p.shift w + p.shift v := by rw [Period.shift,tri_add,map_add]; rfl
    rw [d,← add_assoc,← e]
  have m := (p.wrap_spec x).1
  obtain ⟨a,b,h⟩ := p.wrap_spec (x+p.shift v)
  have q := p.unique_shift (y := x+p.shift v) (u := b) (v := w+v)
    (by rw [h,add_sub_cancel_right]; exact a) (by rw [t,add_sub_cancel_right]; exact m)
  rw [q] at h
  exact add_right_cancel (h.symm.trans t)

variable {r : Run} {j : ℕ} {p : Period} [NeZero (r.a.M j)]
  {u : Field (r.a.M j)} {x : Plane} {R T : ℝ}

def rotateAt (p : Period) (x : Plane) :=
  (rotP p.angle).toIsometryEquiv.trans (IsometryEquiv.addRight x)
def neighbor (M : ℕ) [NeZero M] (i : Site M) (v : Lattice) := red M (repIdx i+v)

lemma rel_wrap (ref : r.reference j p) (u : Field (r.a.M j)) (x : Plane) (i : Index r j)
    (v : Lattice) :
    let y := placeField r j p u x
    p.wrap (rotateAt p (y i) (rel r.a (r.spacing j) u i v)) =
      p.wrap (y (neighbor (r.a.M j) i v)) := by
  intro y
  have q := net_vector (r := r) (j := j) p u x (repIdx i) v
  rw [net_rep,red_rep] at q
  change p.wrap (rotP p.angle _ + placeField r j p u x i) = _
  rw [← q,sub_add_cancel]
  obtain ⟨w,hw⟩ := decompose (M := r.a.M j) (repIdx i+v)
  conv_lhs => rw [hw,net_shift ref,net_rep,wrap_translate]
  rfl

lemma full_ball (ref : r.reference j p) (tp : 0 < T) (rp : 0 < R)
    {i k : Index r j} (ne : k ≠ i)
    (cover : ∀ v, ‖Rigid.T v‖ ≤ R * ‖rel r.a (r.spacing j) u i v‖)
    (d : sepDist p (placeField r j p u x k) (placeField r j p u x i) < T/2) :
    ∃ v ∈ offsets (R*T), neighbor (r.a.M j) i v = k ∧
      ‖rel r.a (r.spacing j) u i v‖ ≤ T/2 := by
  obtain ⟨w,hw⟩ := exists_lt_of_ciInf_lt d
  let v := repIdx k - repIdx i + r.a.M j • w
  have e : neighbor (r.a.M j) i v = k := by
    rw [neighbor,show repIdx i+v = repIdx k+r.a.M j • w by unfold v; abel,
      red_add,red_rep,red_mul,add_zero]
  have nz : v ≠ 0 := fun z => ne (by rw [z,neighbor,add_zero,red_rep] at e; exact e.symm)
  have q := net_vector (r := r) (j := j) p u x (repIdx i) v
  rw [show repIdx i+v = repIdx k+r.a.M j • w by unfold v; abel,
    net_shift ref,net_rep,net_rep,red_rep,add_sub_right_comm] at q
  rw [q,LinearIsometryEquiv.norm_map] at hw
  exact ⟨v,mem_offsets.mpr ⟨nz,(cover v).trans (mul_le_mul_of_nonneg_left
    (by linarith) rp.le)⟩,e,hw.le⟩

lemma window (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a) (s : r.Spaced j)
    (ref : r.reference j p) (fit : 8*R*T ≤ r.a.M j)
    (rp : 0 < R) (tp : 0 < T) (cover : 2 ≤ R*r.spacing j)
    (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane) (i : Index r j) :
    let y := placeField r j p u x
    WindowAt p r.a.η y i R T (rel r.a (r.spacing j) u i)
      (neighbor (r.a.M j) i) (rotateAt p (y i)) := by
  intro y
  have b := v.2.2.2.2.2.2.2.1
  have η := v.2.2.1
  have l : 16*r.a.η ≤ r.spacing j := sm.2.2 _ (s.1 _ le_rfl).1
  have lp : 0 < r.spacing j := by linarith
  have e : 1620*r.a.b ≤ r.spacing j/2 := by linarith [sm.2.1]
  have d (k) : ‖Rigid.T k‖ ≤ R * ‖rel r.a (r.spacing j) u i k‖ := by
    have m := mul_le_mul_of_nonneg_left (rel_lower h b c.1 lp e i k) rp.le
    linarith [mul_le_mul_of_nonneg_right cover (norm_nonneg (Rigid.T k)),norm_nonneg (Rigid.T k)]
  refine ⟨tp,?_,rel_zero _ _ _ _,by rw [neighbor,add_zero,red_rep],?_,?_,
    rel_wrap ref u x i,?_,fun k n => full_ball ref tp rp n d⟩
  · rw [ref]
    linarith [mul_le_mul_of_nonneg_right fit lp.le,mul_le_mul_of_nonneg_right cover tp.le]
  · intro k z n
    have a := (abs_le.mp (rel_distance h b c.1 lp i k z)).1
    have t := norm_one _ (sub_ne_zero.mpr n)
    linarith [mul_le_mul_of_nonneg_right e (norm_nonneg (Rigid.T (k-z))),
      mul_le_mul_of_nonneg_left t lp.le]
  · intro k z n
    refine lt_of_lt_of_le (by linarith : r.a.η < 2*r.a.η) (le_ciInf ?_)
    exact delta_lower ref c.1 η (by linarith) h (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right sm.2.1 (Real.sqrt_nonneg r.a.β),
        mul_nonneg b.le (Real.sqrt_nonneg r.a.β)]) x n
  intro k hk z hz eq
  rw [neighbor,neighbor,red_add,red_add,add_right_inj] at eq
  exact red_inj (M := r.a.M j) (D := R*T) (by positivity) (by linarith) hk hz eq

end Orient.Evo.Low
