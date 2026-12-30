import Order.SourceCountWeight
import Orient.Swap.Loc.Embedding
import Orient.Swap.Loc.Insert

/-! Keep the field and the lifted, coloured remainder in the annulus
construction so that they can be used as a specific summand. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical ENNReal
namespace Orient.Swap.Str.SourceCount
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
  {A : Cloud} {F : Patch} {l : ℕ → ℝ}

private lemma sew_old (hb : 0 < a.β) (es : EdgeScale a (l j))
    (src : Source a j l p ν A F) (col : ∀ x ∈ A, ∀ k ∈ x.2, k ≤ a.topBit j) :
    sewing a j (l j) p ν true false A (field a j (l j) p ν F)
      (up p ν.1 (A \ patchPart (a.R j) p F)) := by
  let V := supplied (a.R j) true false
  let P := patchPart (a.R j) p F
  let D := A \ P
  let u := field a j (l j) p ν F
  let Y := physical a j (l j) p ν u
  have hR : 4 ≤ a.R j := by have := src.size.big; omega
  obtain ⟨sub,card⟩ := patch_card src.good col
  have dom : ∀ x ∈ D, x.1 ∈ p.domain :=
    fun _ h => (src.good.2.2.2.1 _ (mem_sdiff.mp h).1).1
  have old : V.image (fun v => (p.wrap (Y v),(∅ : Bits))) = P := by
    refine image_congr fun v hv => Prod.ext (congrArg p.wrap ?_) rfl
    exact field_eq hb F hv
  obtain ⟨size,edges⟩ := regular_bounds hR es src.reg
  refine ⟨fun v hv => ite_eq_right hv,by simp,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine inside_congr (by omega) ?_ (core_in src.η hR src.good col hy)
    intro v hv
    have e := boundary_iff.mp hv
    exact (field_eq (l := l j) (p := p) (ν := ν) hb F
      (annulus_mem.mpr ⟨e.ge,by omega⟩)).symm
  · change A = V.image (fun v => (p.wrap (Y v),(∅:Bits))) ∪ Run.move p id (up p ν.1 D)
    rw [old,down_up dom]
    exact (union_sdiff_of_subset sub).symm
  · have cnt : (up p ν.1 D).card = D.card := card_image_of_injOn (up_inj (z := ν.1) dom)
    change A.card = V.card + (up p ν.1 D).card
    rw [cnt]
    change A.card = (supplied (a.R j) true false).card + D.card
    rw [← card,add_comm]
    exact (card_sdiff_add_card_eq_card sub).symm
  · intro v hv
    rw [field,ite_eq_left hv,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left (size v hv) (Real.sqrt_nonneg _)).trans_eq (by ring)
  intro v hv w hw b h
  rw [field,ite_eq_left hv,field,ite_eq_left hw,← smul_sub,← map_sub,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (edges v hv w hw b h) (Real.sqrt_nonneg _)

private lemma old_labels (good : F ∈ completions a j p ν A true)
    (col : ∀ x ∈ A, ∀ k ∈ x.2, k ≤ a.topBit j) :
    let V := supplied (a.R j) true false
    ∃ (x : V → Plane) (v : V → Lattice), (Function.Injective x ∧ zeroLabels x ⊆ A) ∧
      zeroLabels x = patchPart (a.R j) p F ∧ shiftedLabels p x v = restrict V F := by
  intro V
  let x := fun i : V => p.wrap (F i)
  choose v hv using fun i : V => (p.wrap_spec (F i)).2
  have labels : zeroLabels x = patchPart (a.R j) p F := by
    ext y
    simp only [zeroLabels,patchPart,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨sub,card⟩ := patch_card good col
  have inj : Set.InjOn (patchPoint p F) ↑V := card_image_iff.mp card
  refine ⟨x,v,⟨?_,labels.le.trans sub⟩,labels,funext fun i => (hv i).symm⟩
  intro i k e
  exact Subtype.ext (inj i.property k.property (Prod.ext e rfl))

private lemma old_field (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) (F : Patch) :
    let V := supplied (a.R j) true false
    extendByZero V (scaledInput a j l p ν (restrict V F)) = field a j l p ν F := by
  intro V
  funext v
  by_cases hv : v ∈ V
  · rw [field,ite_eq_left hv]
    exact congrFun (restrict_extend V (scaledInput a j l p ν (restrict V F))) ⟨v,hv⟩
  rw [field,ite_eq_right hv]
  exact dite_eq_right hv

private lemma old_sample (c : End.Context a U j p q ν) (es : EdgeScale a ((run a U).spacing j))
    (src : Source a j (run a U).spacing p ν A F) (col : ∀ x ∈ A, ∀ k ∈ x.2, k ≤ a.topBit j)
    (old : 0 < (run a U).old j p ν A) (pos : 0 < (run a U).gamma j p ν A) :
    let r := run a U
    let D := A \ patchPart (a.R j) p F
    let e := sample r j p q ν true (up p ν.1 D) (restrict (supplied (a.R j) true false) F)
    e.physical = A ∧ initialSource r j p ν e := by
  intro r D e
  have sew := sew_old c.cold.1 es src col
  have fld : e.field = field a j (r.spacing j) p ν F := old_field a j _ p ν F
  have eq : e.physical = A := by
    change wrappedSites p (physical a j (r.spacing j) p ν e.field)
      (supplied (a.R j) true false) ∪ End.down p (up p ν.1 D) = A
    rw [wrapped_labels,fld]
    exact sew.2.2.2.1.symm
  refine ⟨eq,⟨?_,rfl,?_⟩,rfl,rfl,?_,F,eq.symm ▸ src,fld⟩
  · change sewing a j (r.spacing j) p ν true false e.physical e.field (up p ν.1 D)
    rw [eq,fld]
    exact sew
  · change 0 < r.gamma j p ν e.physical ∧ 0 < r.old j p ν e.physical
    rw [eq]
    exact ⟨pos,old⟩
  intro x hx
  change x ∈ up p ν.1 D at hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact col y (mem_sdiff.mp hy).1

private lemma centre_core {D : Cloud} {e : Seam} (c : End.Context a U j p q ν)
    (he : e ∈ (run a U).seams j p ν) (hp : e.periodic = false)
    (core : e.core = up p ν.1 D) (dom : ∀ x ∈ D, x.1 ∈ p.domain) :
    let z := centre (a.R j) p ν
    (∀ x ∈ D, liftAt p z x.1 ∈ coreWindow (run a U) j p ν true) ∧ up p z D = up p ν.1 D := by
  intro z
  have long := c.long e
  rw [seamPeriod,hp,ite_eq_right (by decide : ¬false = true)] at long
  have near (x) (hx : x ∈ D) : ‖liftAt p ν.1 x.1-z‖ ≤ 9*End.length (run a U) j := by
    have mem : (liftAt p ν.1 x.1,x.2) ∈ e.core := by
      rw [core]
      exact mem_image.mpr ⟨x,hx,rfl⟩
    exact (c.core he (mem_image_of_mem Prod.fst mem)).1
  have eq (x) (hx : x ∈ D) : liftAt p z x.1 = liftAt p ν.1 x.1 := by
    have b := End.lift_wrap (p := p) ((near x hx).trans (by linarith only [long,c.lp]))
    rwa [wrap_liftAt _ (dom _ hx)] at b
  constructor
  · intro x hx
    rw [eq x hx]
    exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact near x hx)
  exact image_congr fun x hx => Prod.ext (eq x hx) rfl

private lemma single {r : Run} (q : Period) (x : supplySpace (r.a.R j) true false)
    (v : supplied (r.a.R j) true false → Lattice)
    (hx : Function.Injective x ∧ zeroLabels x ⊆ A)
    (window : ∀ y ∈ A \ zeroLabels x, liftAt p (centre (r.a.R j) p ν) y.1 ∈ coreWindow r j p ν true)
    (core : up p (centre (r.a.R j) p ν) (A \ zeroLabels x) = up p ν.1 (A \ zeroLabels x)) :
    physicalWeight r j p q ν true false (up p ν.1 (A \ zeroLabels x)) (shiftedLabels p x v) ≤
      fibreMass r j p q ν true false A := by
  unfold fibreMass
  refine le_trans ?_ (ENNReal.le_tsum x)
  simp only [ite_eq_left hx,Bool.false_eq_true,↓reduceIte,liftedDensity,ite_eq_left window,core]
  exact ENNReal.le_tsum (f := fun w => physicalWeight r j p q ν true false
    (up p ν.1 (A \ zeroLabels x)) (shiftedLabels p x w)) v

lemma old_term (c : End.Context a U j p q ν) (size' : FillSize a j ((run a U).spacing j))
    (es : EdgeScale a ((run a U).spacing j)) (col : Coloured (a.topBit j+1) A)
    (old : 0 < (run a U).old j p ν A) (pos : 0 < (run a U).gamma j p ν A) :
    let r := run a U
    ENNReal.ofReal (r.gamma j p ν A * exp (r.localH j p ν A)) ≤ fibreMass r j p q ν true false A := by
  intro r
  obtain ⟨F,good,on'⟩ := old_view (a := a) (l := r.spacing) (j := j) (p := p) (ν := ν) (B := A) old
  have src : Source a j r.spacing p ν A F :=
    ⟨size',(period_bounds c.num c.scale c.hp).2.2.2.1,c.η,good,on'⟩
  have marks : ∀ x ∈ A, ∀ k ∈ x.2, k ≤ a.topBit j :=
    fun x hx k hk => Nat.le_of_lt_succ (col x hx k hk)
  obtain ⟨x,v,hx,labels,shift⟩ := old_labels good marks
  obtain ⟨eq,initial⟩ := old_sample c es src marks old pos
  let D := A \ patchPart (a.R j) p F
  have dom : ∀ y ∈ D, y.1 ∈ p.domain := fun y hy => (good.2.2.2.1 y (mem_sdiff.mp hy).1).1
  obtain ⟨window,core⟩ := centre_core c initial.1 initial.2.2.1 rfl dom
  rw [← labels] at window core
  have lower := single (r := r) (j := j) (p := p) (ν := ν) q x v hx window core
  rw [← shift,← labels] at initial eq
  exact (weight_value (r := r) (o := true) (q := q) (D := up p ν.1 (A \ zeroLabels x))
    (Y := shiftedLabels p x v) c.cold.1 pos initial eq).ge.trans lower

end Orient.Swap.Str.SourceCount
