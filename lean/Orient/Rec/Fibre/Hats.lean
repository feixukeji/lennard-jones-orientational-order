import Orient.Rec.Fibre.Mesh

noncomputable section
open LJ LJ.Local Set Filter MeasureTheory
open scoped Classical Topology
namespace Orient.Rec.Fibre.Mesh
open Rigid Concrete

def hat (x : Plane) := max 0 (1-max (max |U x| |V x|) |U x+V x|)
def interp (A : Finset Lattice) (P : Concrete.Patch) (x : Plane) :=
  ∑ v ∈ A, hat (x-T v) • P v

def op (a b : Plane) : Rigid.Op := U.smulRight a + V.smulRight b
lemma op_apply (a b x) : op a b x = U x • a + V x • b := rfl

def face (P : Concrete.Patch) (v : Lattice) :=
  op (P (v+(1,0))-P v) (P (v+(0,1))-P v)
def reverseFace (P : Concrete.Patch) (v : Lattice) :=
  op (P v-P (v-(1,0))) (P v-P (v-(0,1)))

lemma hat_lip : ∃ K, LipschitzWith K hat := by
  have u := lipschitzWith_one_norm.comp U.lipschitzWith
  have v := lipschitzWith_one_norm.comp V.lipschitzWith
  have w := lipschitzWith_one_norm.comp (U.lipschitzWith.add V.lipschitzWith)
  simp only [Function.comp_def,Real.norm_eq_abs] at u v w
  exact ⟨_,(LipschitzWith.const 0).max ((LipschitzWith.const 1).sub ((u.max v).max w))⟩

lemma interp_lip (A : Finset Lattice) (P : Concrete.Patch) :
    ∃ K, LipschitzWith K (interp A P) := by
  induction A using Finset.induction_on with
  | empty => rw [show interp ∅ P = fun _ => 0 by funext; simp [interp]]; exact ⟨_,LipschitzWith.const _⟩
  | insert i A hi ih =>
    obtain ⟨K,h⟩ := ih
    obtain ⟨_,g⟩ := hat_lip
    let c := (ContinuousLinearMap.id ℝ ℝ).smulRight (P i)
    have m := c.lipschitzWith.comp (g.comp (LipschitzWith.id.sub (LipschitzWith.const (T i))))
    rw [show interp (insert i A) P = (c ∘ hat ∘ (fun x => x-T i)) + interp A P by
      funext x; simp only [interp,Finset.sum_insert hi]; rfl]
    exact ⟨_,m.add h⟩

lemma weight {x : Plane} (h : x ∈ tri) :
    hat x = 1-(U x+V x) ∧
    hat (x-T (1,0)) = U x ∧ hat (x-T (0,1)) = V x := by
  obtain ⟨a,b,c⟩ := h
  simp only [hat,map_sub,U_T,V_T,Int.cast_zero,Int.cast_one,sub_zero]
  rw [abs_of_pos a,abs_of_pos b,abs_of_pos (add_pos a b),
    abs_of_neg (by linarith : U x-1 < 0),abs_of_neg (by linarith : V x-1 < 0),
    abs_of_neg (by linarith : U x-1+V x < 0),abs_of_neg (by linarith : U x+(V x-1) < 0)]
  constructor
  · rw [max_eq_right (max_le (by linarith) (by linarith) : max (U x) (V x) ≤ U x+V x),
      max_eq_right (by linarith)]
  constructor
  · rw [max_eq_left (by linarith : V x ≤ -(U x-1)),
      max_eq_left (by linarith : -(U x-1+V x) ≤ -(U x-1)),max_eq_right (by linarith)]
    ring
  rw [max_eq_right (by linarith : U x ≤ -(V x-1)),
    max_eq_left (by linarith : -(U x+(V x-1)) ≤ -(V x-1)),max_eq_right (by linarith)]
  ring

lemma active {x : Plane} (h : x ∈ tri) (w : Lattice) (e : hat (x-T w) ≠ 0) :
    w = 0 ∨ w = (1,0) ∨ w = (0,1) := by
  obtain ⟨a,b,c⟩ := h
  have u : max (max |U x-w.1| |V x-w.2|) |U x-w.1+(V x-w.2)| < 1 := by
    apply lt_of_not_ge
    intro bad
    apply e
    simp only [hat,map_sub,U_T,V_T]
    exact max_eq_left (by linarith)
  simp only [max_lt_iff,abs_lt] at u
  have g : -1 < w.1 := by exact_mod_cast (show (-1:ℝ) < w.1 by linarith)
  have k : -1 < w.2 := by exact_mod_cast (show (-1:ℝ) < w.2 by linarith)
  have l : w.1+w.2 < 2 := by exact_mod_cast (show (w.1:ℝ)+w.2 < 2 by linarith)
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  omega

lemma affine {A : Finset Lattice} {v : Lattice} (P : Concrete.Patch)
    (a : v ∈ A) (b : v+(1,0) ∈ A) (c : v+(0,1) ∈ A) {x : Plane} (h : x-T v ∈ tri) :
    interp A P x = P v + face P v (x-T v) := by
  let F : Finset Lattice := {v,v+(1,0),v+(0,1)}
  have t : F ⊆ A := by
    intro i hi
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have off (i) (_ : i ∈ A) (m : i ∉ F) : hat (x-T i) • P i = 0 := by
    suffices hat (x-T i) = 0 by rw [this,zero_smul]
    by_contra e
    have w : hat ((x-T v)-T (i-v)) ≠ 0 := by
      rw [show T (i-v) = T i-T v from (triPoint_sub _ _ _).symm,sub_sub_sub_cancel_right]; exact e
    apply m
    simp only [F,Finset.mem_insert,Finset.mem_singleton]
    exact (active h _ w).imp sub_eq_zero.mp (Or.imp sub_eq_iff_eq_add'.mp sub_eq_iff_eq_add'.mp)
  have ne : v ∉ ({v+(1,0),v+(0,1)} : Finset Lattice) := by
    simp [Prod.ext_iff]
  have ne' : v+(1,0) ∉ ({v+(0,1)} : Finset Lattice) := by simp
  obtain ⟨e,f,g⟩ := weight h
  rw [interp,← Finset.sum_subset t off]
  unfold F
  have add (w) : T (v+w) = T v+T w := triPoint_add _ _ _
  rw [Finset.sum_insert ne,
    Finset.sum_insert ne',Finset.sum_singleton,e,add,add,
    ← sub_sub x,← sub_sub x,f,g,face,op_apply]
  module

lemma derivative {A : Finset Lattice} {v : Lattice} (P : Concrete.Patch)
    (a : v ∈ A) (b : v+(1,0) ∈ A) (c : v+(0,1) ∈ A) {x : Plane} (h : x-T v ∈ tri) :
    fderiv ℝ (interp A P) x = face P v := by
  have e : interp A P =ᶠ[𝓝 x] fun y => P v + face P v (y-T v) := by
    filter_upwards [(tri_open.preimage (continuous_id.sub (continuous_const (y := T v)))).mem_nhds h]
      with y hy
    exact affine P a b c hy
  rw [e.fderiv_eq]
  simp only [map_sub,← add_sub_assoc]
  exact (((face P v).hasFDerivAt.const_add (P v)).sub_const _).fderiv

lemma mirrored (A : Finset Lattice) (P : Concrete.Patch) (x : Plane) :
    interp A P x = interp (A.image Neg.neg) (fun i => P (-i)) (-x) := by
  rw [interp,interp,Finset.sum_image neg_injective.injOn]
  apply Finset.sum_congr rfl
  intro i _
  have t : T (-i) = -T i := by simpa [triPoint_zero] using (triPoint_sub 1 0 i).symm
  rw [t,neg_neg,show -x - -T i = -(x-T i) by abel]
  simp only [hat,map_neg,abs_neg,← neg_add]

lemma reverse_derivative {A : Finset Lattice} {v : Lattice} (P : Concrete.Patch)
    (a : v ∈ A) (b : v-(1,0) ∈ A) (c : v-(0,1) ∈ A) {x : Plane} (h : T v-x ∈ tri) :
    fderiv ℝ (interp A P) x = reverseFace P v := by
  let B := A.image Neg.neg
  let Q := fun i => P (-i)
  have m : -v ∈ B := Finset.mem_image_of_mem _ a
  have n : -v+(1,0) ∈ B := Finset.mem_image.mpr ⟨_,b,by abel⟩
  have l : -v+(0,1) ∈ B := Finset.mem_image.mpr ⟨_,c,by abel⟩
  have t : T (-v) = -T v := by simpa [triPoint_zero] using (triPoint_sub 1 0 v).symm
  have w : -x-T (-v) ∈ tri := by rw [t,show -x - -T v = T v - x by abel]; exact h
  have e : interp A P =ᶠ[𝓝 x] fun y => Q (-v) + face Q (-v) (-y-T (-v)) := by
    have o : IsOpen {y | -y-T (-v) ∈ tri} := tri_open.preimage (continuous_id.neg.sub continuous_const)
    filter_upwards [o.mem_nhds w] with y hy
    exact (mirrored A P y).trans (affine Q m n l hy)
  rw [e.fderiv_eq]
  simp only [map_sub,map_neg,← add_sub_assoc]
  refine Eq.trans ((((face Q (-v)).hasFDerivAt.neg.const_add (Q (-v))).sub_const _).fderiv) ?_
  ext y : 1
  simp only [neg_apply,face,reverseFace,op_apply,Q,neg_neg,
    show -(-v+(1,0)) = v-(1,0) by abel,show -(-v+(0,1)) = v-(0,1) by abel]
  module

end Orient.Rec.Fibre.Mesh
