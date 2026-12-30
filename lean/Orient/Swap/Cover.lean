import Orient.Swap.Edges
import Orient.Swap.Smooth

/-! Extraction of all supplied annulus labels, retaining the unordered
coloured core. Tested vertices below the radius R stay in the core. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

lemma inside_congr {n : ℕ} (hn : 0 < n) {X Y : Patch}
    (h : ∀ v ∈ Concrete.boundary n, X v = Y v) {x : Plane} (a : inside n X x) :
    inside n Y x := by
  constructor
  · intro v hv
    rw [← h _ hv,← h _ (next_step hn hv).1]
    exact a.1 _ hv
  apply a.2.trans_eq
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h _ hv,h _ (next_step hn hv).1]

variable {a : Params} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud} {X : Patch}

lemma wrap_liftAt {y : Plane} (z : Plane) (h : y ∈ p.domain) :
    p.wrap (liftAt p z y) = y := wrap_shift h _

lemma in_support {C : Cloud} {x : Plane × Bits} (hx : x ∈ C) (h : x.1 ∈ p.domain)
    (z : Plane) : liftAt p z x.1 ∈ support p C := by
  have e : ∃ v : Lattice, liftAt p z x.1 = x.1 - p.shift v := ⟨_,rfl⟩
  obtain ⟨v,eq⟩ := e
  exact mem_iUnion₂.mpr ⟨x.1,⟨⟨x,hx,rfl⟩,h⟩,-v,by simp only [shift_neg,eq]; abel⟩

def patchPoint (p : Period) (X : Patch) (v : Lattice) : Plane × Bits := (p.wrap (X v),∅)

lemma assigned (good : X ∈ completions a j p ν A true)
    (col : ∀ x ∈ A, ∀ k ∈ x.2, k ≤ a.topBit j)
    {v : Lattice} (hv : v ∈ supplied (a.R j) true false) :
    patchPoint p X v ∈ A ∧ liftAt p ν.1 (patchPoint p X v).1 = X v := by
  have vp := annulus_patch hv
  obtain ⟨x,_,eq,hx,bits⟩ := good.2.2.2.2.2.2.1 v (in_extended vp)
  have mem := hx.mpr (annulus_mem.mp hv).2
  have zero : x.2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
    (bits vp k hk).not_ge (col x mem k hk)
  have e : patchPoint p X v = x := by
    rw [patchPoint,← eq,wrap_liftAt _ (good.2.2.2.1 x mem).1]
    exact Prod.ext rfl zero.symm
  rw [e]
  exact ⟨mem,eq⟩

def patchPart (R : ℕ) (p : Period) (X : Patch) :=
  (supplied R true false).image (patchPoint p X)

lemma patch_card (good : X ∈ completions a j p ν A true)
    (col : ∀ x ∈ A, ∀ k ∈ x.2, k ≤ a.topBit j) :
    patchPart (a.R j) p X ⊆ A ∧
    (patchPart (a.R j) p X).card = (supplied (a.R j) true false).card := by
  constructor
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact (assigned good col hv).1
  refine Finset.card_image_of_injOn fun v hv w hw e => ?_
  apply good.2.2.2.2.2.2.2.2.2.1 (in_extended (annulus_patch hv)) (in_extended (annulus_patch hw))
  rw [← (assigned good col hv).2,← (assigned good col hw).2,e]

lemma core_in (hη : 0 < a.η) (hR : 4 ≤ a.R j) (good : X ∈ completions a j p ν A true)
    (col : ∀ x ∈ A, ∀ k ∈ x.2, k ≤ a.topBit j)
    {x : Plane × Bits} (hx : x ∈ A \ patchPart (a.R j) p X) :
    inside (a.R j) X (liftAt p ν.1 x.1) := by
  obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hx
  have hdom := (good.2.2.2.1 x mem).1
  have hxc := Finset.mem_union_right ν.2.1 mem
  have hs := in_support hxc hdom ν.1
  have large : inside (5*a.R j) X (liftAt p ν.1 x.1) := by
    refine inside_congr (by omega) ?_ (good.2.2.2.1 _ mem).2
    intro v hv
    have h := boundary_iff.mp hv
    exact (good.2.2.2.2.2.1 v ⟨h.ge,by omega⟩).symm
  refine inside_core hR good.2.2.2.2.2.2.2.2.2.2.1 hs ?_ large
  intro v hv lo eq
  obtain ⟨y,hy,e,h,_⟩ := good.2.2.2.2.2.2.1 v (in_extended hv)
  have yd : y.1 ∈ p.domain := by
    rcases Finset.mem_union.mp hy with hy|hy
    · exact (good.2.2.2.2.1 y hy).1
    exact (good.2.2.2.1 y hy).1
  have xy : x.1 = y.1 := by
    rw [← wrap_liftAt ν.1 hdom,← wrap_liftAt ν.1 yd,eq,e]
  have same : x = y := by
    by_contra ne
    have d := (good.1 _ hxc _ hy ne).trans_le (sep_norm ..)
    rw [xy,sub_self,norm_zero] at d
    exact hη.not_ge d.le
  have hv' := annulus_mem.mpr ⟨lo,h.mp (same ▸ mem)⟩
  have match' : patchPoint p X v = x := by
    by_contra ne
    have l := (assigned good col hv').1
    have d := (good.1 _ (Finset.mem_union_right _ l) _ hxc ne).trans_le (sep_norm ..)
    rw [patchPoint,← eq,wrap_liftAt _ hdom,sub_self,norm_zero] at d
    exact hη.not_ge d.le
  exact out (Finset.mem_image.mpr ⟨v,hv',match'⟩)

lemma sew (hη : 0 < a.η) (hb : 0 < a.β) (hR : 4 ≤ a.R j) {l : ℝ}
    (scale : EdgeScale a l) (good : X ∈ completions a j p ν A true)
    (col : ∀ x ∈ A, ∀ k ∈ x.2, k ≤ a.topBit j)
    (reg : regularity a j X (motion (a.R j) l p ν) ≠ 0) :
    ∃ u D, sewing a j l p ν true false A u D := by
  let V := supplied (a.R j) true false
  let P := patchPart (a.R j) p X
  let D := A \ P
  let u := field a j l p ν X
  let Y := physical a j l p ν u
  obtain ⟨sub,card⟩ := patch_card good col
  have dom : ∀ x ∈ D, x.1 ∈ p.domain :=
    fun _ h => (good.2.2.2.1 _ (Finset.mem_sdiff.mp h).1).1
  have old : V.image (fun v => (p.wrap (Y v),(∅ : Bits))) = P := by
    refine Finset.image_congr fun v hv => Prod.ext (congrArg p.wrap ?_) rfl
    exact field_eq hb X hv
  obtain ⟨size,edges⟩ := regular_bounds hR scale reg
  refine ⟨u,up p ν.1 D,fun v hv => ite_eq_right hv,by simp,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    refine inside_congr (by omega) ?_ (core_in hη hR good col hy)
    intro v hv
    have e := boundary_iff.mp hv
    exact (field_eq (l := l) (p := p) (ν := ν) hb X
      (annulus_mem.mpr ⟨e.ge,by omega⟩)).symm
  · change A = V.image (fun v => (p.wrap (Y v),(∅:Bits))) ∪ Run.move p id (up p ν.1 D)
    rw [old,down_up dom]
    exact (Finset.union_sdiff_of_subset sub).symm
  · have cnt : (up p ν.1 D).card = D.card :=
      Finset.card_image_of_injOn (up_inj (z := ν.1) dom)
    rw [cnt,← card,add_comm]
    exact (Finset.card_sdiff_add_card_eq_card sub).symm
  · intro v hv
    change ‖field a j l p ν X v‖ ≤ _
    rw [field,ite_eq_left hv,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left (size v hv) (Real.sqrt_nonneg _)).trans_eq (by ring)
  intro v hv w hw b h
  change ‖field a j l p ν X v-field a j l p ν X w‖ ≤ _
  rw [field,ite_eq_left hv,field,ite_eq_left hw,← smul_sub,← map_sub,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (edges v hv w hw b h) (Real.sqrt_nonneg _)

theorem cover {U : Correction} (v : a.Valid) (c : a.Cold) (hR : 4 ≤ a.R j)
    (scale : EdgeScale a ((run a U).spacing j)) :
    Cover (run a U) j p ν := by
  intro A hc pos
  have g := (gamma_range (a := a) (U := U) j p ν A).1
  have h : 0 < old a (run a U).spacing j p ν A := pos_of_mul_pos_left pos g
  obtain ⟨X,good,reg⟩ := regular_witness h
  exact sew v.2.2.1 c.1 hR scale good (fun _ hx => (hc _ hx).2) reg

end Orient.Swap
