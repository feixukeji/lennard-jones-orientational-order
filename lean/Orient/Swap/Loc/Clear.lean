import Orient.Swap.Loc.Exterior
import Orient.Swap.Loc.Core

/-! The only neighbours of a deep supplied vertex are the six supplied
spokes. The three alternatives are a supplied site, a lifted core point,
and (only on prescribed seams) a prescribed exterior point. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
  {e : Seam} {v : Lattice} {x : Plane}

lemma seam_decompose (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν)
    (hx : x ∈ support (seamPeriod p q e) (seamCloud ν e)) :
    let b := seamPeriod p q e
    let Y := seamField (run a U) j p ν e
    (∃ w ∈ supplied (a.R j) e.oldCore e.periodic, ∃ d, x = Y w+b.shift d) ∨
    (∃ y, inside (a.R j) Y y ∧ ∃ d, x = y+b.shift d) ∨
    (e.periodic = false ∧ ∃ y ∈ ν.2.1, ∃ d, x = y.1+p.shift d) := by
  intro b Y
  obtain ⟨u,hu,d,eq⟩ := mem_iUnion₂.mp hx
  obtain ⟨y,hy,rfl⟩ := hu.1
  have t : x = y.1+b.shift d := eq.symm.trans (add_comm _ _)
  by_cases inX : y ∈ e.physical
  · have tor : torus a j ((run a U).spacing j) p ν = q :=
      torus_eq (r := run a U) (p := p) (ν := ν) ref ha
    have mem : y ∈ (supplied (a.R j) e.oldCore e.periodic).image (fun w => (b.wrap (Y w),∅)) ∪
        e.core.image (fun z => (b.wrap z.1,z.2)) := by
      unfold b seamPeriod
      rw [← tor]
      exact he.1.2.2.2.1 ▸ inX
    have get (z) (g : y.1 = b.wrap z) : ∃ d, x = z+b.shift d := by
      obtain ⟨k,hk⟩ := wrap_lift b z
      exact ⟨d-k,by rw [t,g,shift_sub]; nth_rw 2 [hk]; abel⟩
    rcases Finset.mem_union.mp mem with h|h
    · obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨w,hw,get _ (congrArg Prod.fst e.symm)⟩
    obtain ⟨z,hz,eq'⟩ := Finset.mem_image.mp h
    exact Or.inr (Or.inl ⟨z.1,he.1.2.2.1 _ hz,get _ (congrArg Prod.fst eq'.symm)⟩)
  have mem : e.periodic = false ∧ y ∈ ν.2.1 := by
    change y ∈ seamCloud ν e at hy
    cases h : e.periodic <;> simp [seamCloud,h,inX] at hy ⊢
    exact hy
  exact Or.inr (Or.inr ⟨mem.1,y,mem.2,d,by simpa [b,seamPeriod,mem.1] using t⟩)

lemma prescribed_polygon (he : e ∈ (run a U).seams j p ν) (ht : e.periodic = false)
    (hv : v ∈ supplied (a.R j) e.oldCore e.periodic) :
    p.wrap (seamField (run a U) j p ν e v) ∈ polygon a j p ν ∧
    ∀ y ∈ ν.2.1, y.1 ∈ p.domain ∧ y.1 ∉ polygon a j p ν := by
  let r := run a U
  have g := he.1.2.2.2.1
  have supp := he.2.2
  simp only [ht,Bool.false_eq_true,↓reduceIte] at g supp hv
  have mem : (p.wrap (seamField r j p ν e v),∅) ∈ e.physical := by
    rw [g]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  have comp : Nonempty (completions a j p ν e.physical e.oldCore) := by
    cases h : e.oldCore <;> simp only [h,Bool.false_eq_true,↓reduceIte] at supp
    · exact completion (l := r.spacing) (zero_lt_one.trans_eq supp.2.symm)
    exact old_completion (l := r.spacing) supp.2
  obtain ⟨_,h⟩ := comp
  exact ⟨h.2.2.2.1 _ mem,h.2.2.2.2.1⟩

lemma classify_close (s : BandSize a j ((run a U).spacing j)) (n : Numeric a)
    (ts : TestScale a) (sc : LocalScale a) (c : a.Cold) (hp : a.radius j ≤ p.L)
    (pos : 0 < (run a U).Zo j p ν) (ref : (run a U).reference j q)
    (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) (hv : deep (a.R j) v)
    (hx : x ∈ support (seamPeriod p q e) (seamCloud ν e))
    (near : ‖x-seamField (run a U) j p ν e v‖ < 1.4*(run a U).spacing j) :
    let Y := seamField (run a U) j p ν e
    x = Y v ∨ ∃ i, Y (v+eu i) = x := by
  intro Y
  have long := period_long sc s hp ref e
  have mid := middle_range s c he hv
  have hr : 0 < a.R j := by have := s.big; omega
  rcases seam_decompose ref ha he hx with ⟨w,hw,d,rfl⟩|⟨y,hy,d,rfl⟩|⟨ht,y,hy,d,rfl⟩
  · have e := no_shift s long (seam_range s c he hw) mid near
    rw [e,shift_zero,add_zero] at near ⊢
    have b := supplied_close s c ts he hv hw near
    rcases lt_or_eq_of_le b with h|h
    · have eq : w = v := by simp [hex,rad] at h; simp [Prod.ext_iff]; omega
      left; rw [eq]
    obtain ⟨i,hi⟩ := Rigid.hex_one.mp h
    exact Or.inr ⟨i,congrArg Y (sub_eq_iff_eq_add'.mp hi).symm⟩
  · have e := no_shift s long (core_range s c he hy) mid near
    rw [e,shift_zero,add_zero] at near
    exact (near.not_ge (core_far s c he hv hy)).elim
  obtain ⟨poly,out⟩ := prescribed_polygon he ht (deep_mem hv hr)
  exact (near.not_ge (exterior_far s n ts sc c hp pos he hv poly (out _ hy).2 (out _ hy).1 d)).elim

theorem clear_middle (s : BandSize a j ((run a U).spacing j)) (n : Numeric a)
    (ts : TestScale a) (sc : LocalScale a) (c : a.Cold) (hp : a.radius j ≤ p.L)
    (pos : 0 < (run a U).Zo j p ν) (ref : (run a U).reference j q)
    (ha : q.angle = (run a U).fitAngle j p ν) : ClearMiddle (run a U) j p q ν := by
  intro e he _ b v m w hw F y hy ne out
  let Y := seamField (run a U) j p ν e
  obtain ⟨d,hd⟩ := wrap_lift b (Y v)
  have eq (u) : F u = Y (v+u)-b.shift d := by
    change Y (v+u)+(b.wrap (Y v)-Y v) = _
    rw [← neg_sub,sub_eq_iff_eq_add'.mpr hd,sub_eq_add_neg]
  by_contra! bad
  have near : ‖y+b.shift d-Y (v+w)‖ < 1.4*(run a U).spacing j := by
    rw [eq,sub_sub_eq_add_sub] at bad
    exact bad
  rcases classify_close s n ts sc c hp pos ref ha he (deep_mid s m hw)
      (support_shift hy d) near with same|⟨i,same⟩
  · exact ne ((eq w).symm ▸ (eq_sub_iff_add_eq.mpr same))
  apply out
  refine ⟨i,?_⟩
  dsimp only
  rw [eq,← add_assoc]
  exact (eq_sub_iff_add_eq.mpr same.symm).symm

end Orient.Swap
