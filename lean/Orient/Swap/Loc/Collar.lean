import Orient.Swap.Loc.Feasible

/-! The supplied field on an entire middle chart, with the lift of its
root chosen in the fundamental domain, is injective and in the support. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j k : ℕ} {p q : Period} {ν : Channel}
  {e : Seam} {v : Lattice}

lemma chart_inside (rs : RefillScale a) (n : Numeric a) (hk : k ≤ a.topBit j)
    (m : midRoot (a.R j) v) {u : Lattice} (hu : hex u ≤ 4*2^k+1) :
    v+u ∈ supplied (a.R j) e.oldCore e.periodic := by
  have t : 8 ≤ root8 (a.R j) := by
    have b : (8:ℝ)^8 ≤ a.R j := (by norm_num : (8:ℝ)^8 ≤ 10^10).trans
      (rs.large.trans (radius_ge n j))
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by unfold root8; positivity)
      (b.trans_eq (root8_pow _).symm)
  have le : 32*2^k ≤ a.R j := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have b : 32 ≤ root8 (a.R j)^2 := by nlinarith
    exact (mul_le_mul b (scale_root8 rs n hk) (by positivity) (by positivity)).trans_eq
      (by rw [← pow_add,root8_pow])
  have h := (le_max_left (rad u) _).trans hu
  have h' : 1 ≤ 2^k := one_le_pow₀ (by decide)
  obtain ⟨lo,hi⟩ := m
  have ann : v+u ∈ supplied (a.R j) true false := by
    rw [annulus_mem]
    simp only [rad,Prod.fst_add,Prod.snd_add] at h lo hi ⊢
    omega
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ann).1,.inr (annulus_mem.mp ann).1,
    .inr (annulus_mem.mp ann).2⟩

lemma sew_inj {l : ℝ} {o t : Bool} {X D : Cloud} {F : Patch}
    (sew : sewing a j l p ν o t X F D) :
    InjOn (physical a j l p ν F) ↑(supplied (a.R j) o t) := by
  let b := if t then torus a j l p ν else p
  let V := supplied (a.R j) o t
  let g := fun v => (b.wrap (physical a j l p ν F v),(∅:Bits))
  let h := fun x : Plane × Bits => (b.wrap x.1,x.2)
  have cnt : (V.image g ∪ D.image h).card = V.card + D.card :=
    (congrArg Finset.card sew.2.2.2.1.symm).trans sew.2.2.2.2.1
  have eq : (V.image g).card = V.card := by
    have b₀ := Finset.card_union_le (V.image g) (D.image h)
    have b₁ := Finset.card_image_le (s := V) (f := g)
    have b₂ := Finset.card_image_le (s := D) (f := h)
    omega
  intro u hu w hw e
  exact Finset.card_image_iff.mp eq hu hw (by unfold g; rw [e])

lemma seam_domain (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) (kind : e.periodic = false ∨ e.oldCore = true) :
    ∀ x ∈ e.physical, x.1 ∈ (seamPeriod p q e).domain := by
  have supp := he.2.2
  let l := (run a U).spacing
  have tor : torus a j (l j) p ν = q := torus_eq (r := run a U) (p := p) (ν := ν) ref ha
  intro x hx
  rw [seamPeriod]
  cases h : e.periodic with
  | true =>
    have o := kind.resolve_left (by simp [h])
    simp only [h,o,↓reduceIte] at supp
    rw [ite_eq_left rfl,← tor]
    exact (supp.1.2 _ hx).1
  | false =>
    simp only [h,Bool.false_eq_true,↓reduceIte] at supp
    rw [ite_eq_right (by decide : ¬false = true)]
    cases ho : e.oldCore with
    | true =>
      simp only [ho,↓reduceIte] at supp
      have pos : 0 < old a l j p ν e.physical := supp.2
      obtain ⟨_,g⟩ := old_completion pos
      exact (g.2.2.2.1 _ hx).1
    | false =>
      simp only [ho,Bool.false_eq_true,↓reduceIte] at supp
      have pos : 0 < weight a l j p ν e.physical false := zero_lt_one.trans_eq supp.2.symm
      obtain ⟨_,g⟩ := completion pos
      exact (g.2.2.2.1 _ hx).1

lemma seam_support (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) (kind : e.periodic = false ∨ e.oldCore = true)
    {w : Lattice} (hw : w ∈ supplied (a.R j) e.oldCore e.periodic) :
    seamField (run a U) j p ν e w ∈ support (seamPeriod p q e) (seamCloud ν e) := by
  let r := run a U
  let b := seamPeriod p q e
  let Y := seamField r j p ν e
  have ht : torus a j (r.spacing j) p ν = q := torus_eq (r := r) (p := p) (ν := ν) ref ha
  have mem : (b.wrap (Y w),∅) ∈ e.physical := by
    rw [he.1.2.2.2.1]
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,hw,?_⟩)
    change ((if e.periodic then torus a j (r.spacing j) p ν else p).wrap (Y w),∅) = _
    rw [ht]; rfl
  have sub : e.physical ⊆ seamCloud ν e := by
    unfold seamCloud
    split
    · exact Finset.Subset.refl _
    exact Finset.subset_union_right
  obtain ⟨u,hu⟩ := wrap_lift b (Y w)
  exact mem_iUnion₂.mpr ⟨_,⟨⟨_,sub mem,rfl⟩,seam_domain ref ha he kind _ mem⟩,u,
    (add_comm _ _).trans hu.symm⟩

lemma seam_patch (rs : RefillScale a) (n : Numeric a)
    (ref : (run a U).reference j q) (ha : q.angle = (run a U).fitAngle j p ν)
    (he : e ∈ (run a U).seams j p ν) (kind : e.periodic = false ∨ e.oldCore = true)
    (m : midRoot (a.R j) v) (hk : k ≤ a.topBit j) :
    let b := seamPeriod p q e
    let Y := seamField (run a U) j p ν e
    let F := centredField b Y v
    InjOn F ↑(Concrete.ball (4*2^k+1)) ∧
      MapsTo F ↑(Concrete.ball (4*2^k+1)) (support b (seamCloud ν e)) := by
  intro b Y F
  have inc (u) (hu : u ∈ Concrete.ball (4*2^k+1)) :=
    chart_inside (e := e) rs n hk m (ball_mem.mp hu)
  constructor
  · intro u hu w hw e
    exact add_left_cancel (sew_inj he.1 (inc u hu) (inc w hw) (add_right_cancel e))
  intro u hu
  obtain ⟨d,hd⟩ := wrap_lift b (Y v)
  have eq : b.wrap (Y v) - Y v = b.shift (-d) := by
    rw [shift_neg,← neg_sub]
    exact congrArg Neg.neg (sub_eq_iff_eq_add'.mpr hd)
  change Y (v+u) + (b.wrap (Y v)-Y v) ∈ _
  rw [eq]
  exact support_shift (seam_support ref ha he kind (inc _ hu)) _

end Orient.Swap
