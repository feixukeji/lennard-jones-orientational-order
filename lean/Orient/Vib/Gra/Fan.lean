import Orient.Rigid.Star
import Orient.Vib.Area
import Orient.Vib.Orbit

/-! Oriented fans at the actual spacing. We use the attained tolerance in
`deviation`, so the squared fitting error can be summed even for exact stars. -/
noncomputable section
open LJ LJ.Local Orient.Rigid Finset
namespace Orient.Vib

def starError (l : ℝ) (S : Set Plane) (x : Plane) :=
  sInf {u | Good l u S x}

structure Fan (l : ℝ) (S : Set Plane) (x : Plane) where
  v : Fin 6 → Plane
  inj : Function.Injective v
  mem : ∀ i, v i ∈ S
  spoke : ∀ i, near l x (v i)
  covers : ∀ y ∈ S, near l x y → ∃ i, v i = y
  ccw : ∀ i, 0 < Local.cross (v i-x) (v (i+1)-x)

variable {l q : ℝ} {S : Set Plane} {x : Plane}

namespace Fan
def tolerance (f : Fan l S x) :=
  univ.sup' univ_nonempty fun i => max (err l (f.v i-x)) (err l (f.v (i+1)-f.v i))

lemma errors (f : Fan l S x) (i) :
    err l (f.v i-x) ≤ f.tolerance ∧ err l (f.v (i+1)-f.v i) ≤ f.tolerance :=
  max_le_iff.mp (le_sup' (f := fun j => max (err l (f.v j-x))
    (err l (f.v (j+1)-f.v j))) (mem_univ i))

lemma nonneg (f : Fan l S x) : 0 ≤ f.tolerance :=
  (abs_nonneg _).trans (f.errors 0).1

lemma good (f : Fan l S x) (hx : x ∈ S) : Good l f.tolerance S x :=
  ⟨hx,f.v,f.inj,fun i => ⟨f.mem i,f.spoke i⟩,f.covers,
    fun i => ⟨(f.errors i).1,(f.errors i).2,f.ccw i⟩⟩

lemma of_good (h : Good l q S x) : ∃ f : Fan l S x, f.tolerance ≤ q := by
  obtain ⟨_,v,i,m,c,e⟩ := h
  exact ⟨⟨v,i,fun j => (m j).1,fun j => (m j).2,c,fun j => (e j).2.2⟩,
    sup'_le _ _ fun j _ => max_le (e j).1 (e j).2.1⟩

theorem optimal (h : Good l q S x) :
    ∃ f : Fan l S x, f.tolerance = starError l S x ∧ f.tolerance ≤ q := by
  classical
  obtain ⟨a,ha⟩ := of_good h
  let e (b : Fan l S x) (i : Fin 6) := (a.covers _ (b.mem i) (b.spoke i)).choose
  have he (b : Fan l S x) (i) : a.v (e b i) = b.v i :=
    (a.covers _ (b.mem i) (b.spoke i)).choose_spec
  have inj : Function.Injective e := by
    intro b c eq
    have hv : b.v = c.v := by
      funext i
      rw [← he b,← he c,eq]
    cases b; cases c; congr
  let := Fintype.ofInjective e inj
  obtain ⟨f,_,hf⟩ := exists_min_image univ tolerance ⟨a,mem_univ _⟩
  have low : ∀ u, Good l u S x → f.tolerance ≤ u := by
    intro u hu
    obtain ⟨b,hb⟩ := of_good hu
    exact (hf b (mem_univ _)).trans hb
  exact ⟨f,le_antisymm (le_csInf ⟨q,h⟩ (fun _ hu => low _ hu))
    (csInf_le ⟨f.tolerance,fun _ hu => low _ hu⟩ (f.good h.1)),low q h⟩

def edge (f : Fan l S x) (a : ℝ) (i : Fin 6) :=
  rotP a (l⁻¹ • (f.v i-x))

lemma edge_cross (f : Fan l S x) (a : ℝ) (i j : Fin 6) :
    Local.cross (f.edge a i) (f.edge a j) =
      Local.cross (f.v i-x) (f.v j-x) / l^2 := by
  rw [edge,edge,rot_cross]
  simp only [Local.cross,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv,← inv_pow]
  ring

lemma edge_norm (f : Fan l S x) (hl : 0 < l) (a : ℝ) (i j : Fin 6) :
    dist (f.edge a i) (f.edge a j) = ‖f.v i-f.v j‖ / l := by
  rw [edge,edge,(rotP a).isometry.dist_eq,dist_eq_norm,← smul_sub,
    sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

lemma abs_err {v : Plane} (hl : 0 < l) (h : err l v ≤ q) :
    |‖v‖^2-l^2| ≤ q*l^2 := by
  have h' : 0 < l^2 := by positivity
  rw [err,← div_self h'.ne',← sub_div,
    abs_div,abs_of_pos h',div_le_iff₀ h'] at h
  exact h

theorem fit (f : Fan l S x) (hl : 0 < l) (h : f.tolerance ≤ 1/50) :
    ∃ a, ∀ i, dist (f.edge a i) (T (eu i)) ≤ 7*f.tolerance := by
  have step (i : Fin 6) : ‖f.v (i+1)-x-rot6 (f.v i-x)‖ ≤ 6/5*f.tolerance*l := by
    apply hex_step hl f.nonneg h (abs_err hl (f.errors i).1)
      (abs_err hl (f.errors (i+1)).1) _ (f.ccw i)
    rw [sub_sub_sub_cancel_right]
    exact abs_err hl (f.errors i).2
  obtain ⟨a,ha⟩ := turn_to (l⁻¹ • (f.v 0-x)) (T (eu 0))
  let d (i) := dist (f.edge a i) (T (eu i))
  have d0 : d 0 ≤ f.tolerance := by
    rw [show d 0 = _ from ha,unit_norm,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply length_err (by positivity)
    rw [mul_pow,inv_pow,← div_eq_inv_mul]
    exact (f.errors 0).1
  have ds (i : Fin 6) : d (i+1) ≤ d i + 6/5*f.tolerance := by
    unfold d
    rw [unit_next,add_comm (dist _ _)]
    apply (dist_triangle _ (rot6 (f.edge a i)) _).trans
    rw [rot6.isometry.dist_eq]
    refine add_le_add_left ?_ _
    rw [edge,edge,← rotP_rot6,(rotP a).isometry.dist_eq,dist_eq_norm,map_smul,
      ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hl,mul_comm l]
    exact step i
  have h1 : d 1 ≤ d 0 + 6/5*f.tolerance := ds 0
  have h2 : d 2 ≤ d 1 + 6/5*f.tolerance := ds 1
  have h3 : d 3 ≤ d 2 + 6/5*f.tolerance := ds 2
  have h4 : d 4 ≤ d 3 + 6/5*f.tolerance := ds 3
  have h5 : d 5 ≤ d 4 + 6/5*f.tolerance := ds 4
  refine ⟨a,fun i => ?_⟩
  change d i ≤ _
  fin_cases i <;> norm_num <;> linarith [f.nonneg]

private lemma gap {i j : Fin 6} (ne : i ≠ j) (left : i ≠ j+1) (right : j ≠ i+1) :
    3/2 ≤ dist (T (eu i)) (T (eu j)) := by
  have test : ∀ i j : Fin 6, i ≠ j → i ≠ j+1 → j ≠ i+1 →
      let v := eu i-eu j
      3 ≤ v.1^2+v.1*v.2+v.2^2 := by decide
  have h : (3:ℝ) ≤ dist (T (eu i)) (T (eu j))^2 := by
    rw [dist_eq_norm,triPoint_sub,norm_sq]
    exact_mod_cast test i j ne left right
  nlinarith [dist_nonneg (x := T (eu i)) (y := T (eu j))]

theorem adjacent (f : Fan l S x) (hl : 0 < l) (h : f.tolerance ≤ 1/100)
    (i j : Fin 6) : near l (f.v i) (f.v j) ↔ j = i+1 ∨ i = j+1 := by
  constructor
  · intro hn
    by_contra! bad
    obtain ⟨a,ha⟩ := f.fit hl (by linarith)
    have d : dist (f.edge a j) (f.edge a i) ≤ 13/10 := by
      rw [f.edge_norm hl,div_le_iff₀ hl]; exact hn.2
    linarith [gap (show j ≠ i from fun he => hn.1 (congrArg f.v he)) bad.1 bad.2,
      dist_triangle4 (T (eu j)) (f.edge a j) (f.edge a i) (T (eu i)),
      dist_comm (T (eu j)) (f.edge a j),ha i,ha j]
  · have a (k) : near l (f.v k) (f.v (k+1)) := by
      refine ⟨f.inj.ne (by omega),le_of_sq_le_sq ?_ (by positivity)⟩
      nlinarith [(abs_le.mp (abs_err hl (f.errors k).2)).2,
        mul_le_mul_of_nonneg_right h (sq_nonneg l)]
    rintro (rfl|rfl)
    · exact a i
    exact ⟨(a j).1.symm,by rw [norm_sub_rev]; exact (a j).2⟩

end Fan
end Orient.Vib
