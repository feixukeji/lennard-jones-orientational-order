import Order.OldPeriodic
import Order.StripRefill
import Order.LastComplete
import Order.ExchangeMotion
import Order.TrialMeas

/-! Deterministic support of the two exchanges. The second old input
retains a witness for the original core and for the source field on
the whole region needed by the new strip. -/
noncomputable section
open LJ LJ.Local Filter
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def continuing (r : Run) (j n : ℕ) (p : Period) (ν : Channel) (x : Seam) :=
  x ∈ r.seams j p ν ∧ x.oldCore = true ∧ x.periodic = true ∧
  ∃ z, initialSource r j p ν z ∧ x.core = z.core ∧
    (∀ v, rad v < 2*r.a.R j → x.field v = z.field v) ∧
    ∀ v ∈ region (r.a.R j) n, x.field v = z.field v

def passSource (r : Run) (j n : ℕ) (p : Period) (ν : Channel) (both : Bool) (x : Seam) :=
  if both then continuing r j (n+1) p ν x else initialSource r j p ν x

def freshSeam (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (K : ℝ) (y : Seam) :=
  IdealSample r j p q ν K y ∧ y.oldCore = false ∧ y.periodic = true

def plusSeam (r : Run) (j n : ℕ) (p q : Period) (ν : Channel) (both : Bool) (x y : Seam) :=
  outputSeam r j p q ν both both (if both then x.core else y.core)
    (exchange (r.a.R j) (n+1) both x.field y.field)

def minusSeam (r : Run) (j n : ℕ) (p q : Period) (ν : Channel) (both : Bool) (x y : Seam) :=
  outputSeam r j p q ν (!both) true (if both then y.core else x.core)
    (exchange (r.a.R j) (n+1) both y.field x.field)

variable {a : Params} {U : Correction} {j n : ℕ} {p q : Period} {ν : Channel}
  {both : Bool} {x y : Seam} {K : ℝ}

lemma pass_source (h : passSource (run a U) j n p ν both x) :
    oldStrip (run a U) j n p ν x ∧ x.oldCore = true ∧ x.periodic = both := by
  cases both
  · change initialSource _ _ _ _ _ at h
    obtain ⟨hx,ho,ht,_,F,src,eq⟩ := h
    exact ⟨⟨hx,F,src.reg,fun v _ => congrFun eq v⟩,ho,ht⟩
  change continuing _ _ _ _ _ _ at h
  obtain ⟨hx,ho,ht,z,⟨_,_,_,_,F,src,eq⟩,_,_,same⟩ := h
  exact ⟨⟨hx,F,src.reg,fun v m => (same v m).trans (congrFun eq v)⟩,ho,ht⟩

lemma exchanged_inner {R : ℕ} (hw : 0 < width R (n+1)) (both : Bool) (X Y : Patch)
    (i) (h : rad i < 2*R) :
    exchange R (n+1) both X Y i = (if both then X else Y) i := by
  simpa only [Run.mask,ite_eq_left h] using congrFun (exchange_inside X Y hw both) i

lemma exchanged_outer (R n : ℕ) (both : Bool) (X Y : Patch)
    (i) (h : 9*R ≤ 2*rad i) : exchange R (n+1) both X Y i = X i := by
  simpa only [Run.mask,ite_eq_left h] using congrFun (exchange_outside X Y R n both) i

theorem first_support (c : End.Context a U j p q ν)
    (rs : RefillScale a) (sc : SpokeScale a) (sw : SpokeScale (wider a))
    (ref : End.referenceSeam (run a U) j p q ν) (br : End.bitRange a j)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) (persist : Persists (run a U) j)
    (hw : 0 < width (a.R j) (n+1)) (hx : initialSource (run a U) j p ν x)
    (hy : freshSeam (run a U) j p q ν K y)
    (fp : fitField a j ((run a U).spacing j) false false
      (exchange (a.R j) (n+1) false x.field y.field))
    (fq : fitField a j ((run a U).spacing j) true true
      (exchange (a.R j) (n+1) false y.field x.field))
    (mp : middleStrict a j (exchange (a.R j) (n+1) false x.field y.field))
    (mq : middleStrict a j (exchange (a.R j) (n+1) false y.field x.field)) :
    let r := run a U
    finalRefill r j p ν (plusSeam r j n p q ν false x y) ∧
      continuing r j n p ν (minusSeam r j n p q ν false x y) := by
  intro r
  let R := a.R j
  let P := exchange R (n+1) false x.field y.field
  let Q := exchange R (n+1) false y.field x.field
  obtain ⟨hy,yo,yt⟩ := hy
  have ys := hy.1
  have empty : y.core = ∅ := ys.1.2.1 yo
  obtain ⟨xs,xo,xt,col,F,src,eq⟩ := hx
  have h := xs.2.2
  simp only [xo,xt,Bool.false_eq_true,↓reduceIte] at h
  have low := inner_strict (Z := P) c.toBandSize ys yo yt (exchanged_inner hw false _ _)
  have outer (v) (lo : 9*R ≤ 2*rad v) (hi : rad v < 5*R) :
      physical a j (r.spacing j) p ν P v = F v := by
    rw [physical,show P v = x.field v from exchanged_outer R n false _ _ v lo,eq]
    exact field_eq c.cold.1 F (annulus_mem.mpr ⟨by omega,hi⟩)
  obtain ⟨plus,_,witness⟩ := first_refill c rs sc sw h.2 src fp outer mp low
  have inner : ∀ v, rad v < 2*R → Q v = x.field v := exchanged_inner hw false _ _
  have st : Stitch a U j p q ν x y Q :=
    ⟨c,xs,xo,xt,ys,yt,inner,exchanged_outer R n false _ _,fq,mq⟩
  constructor
  · rw [plusSeam,ite_eq_right (by decide : ¬ false = true),empty]
    exact ⟨plus,rfl,rfl,witness⟩
  exact ⟨st.old_periodic ref br d col persist,rfl,rfl,x,⟨xs,xo,xt,col,F,src,eq⟩,rfl,
    inner,fun _ m => exchange_region y.field x.field hw false m⟩

theorem second_support (c : End.Context a U j p q ν)
    (sm : Evo.Low.Small a) (fine : Evo.Low.Fine a)
    (ref : End.referenceSeam (run a U) j p q ν) (br : End.bitRange a j)
    (d : a.c ∈ Set.Ioc (0:ℝ) (1/100)) (persist : Persists (run a U) j)
    (hw : 0 < width (a.R j) (n+1)) (hx : continuing (run a U) j (n+1) p ν x)
    (hy : freshSeam (run a U) j p q ν K y)
    (fp : fitField a j ((run a U).spacing j) true true
      (exchange (a.R j) (n+1) true x.field y.field))
    (fq : fitField a j ((run a U).spacing j) false true
      (exchange (a.R j) (n+1) true y.field x.field))
    (mp : middleStrict a j (exchange (a.R j) (n+1) true x.field y.field))
    (mq : middleStrict a j (exchange (a.R j) (n+1) true y.field x.field)) :
    let r := run a U
    plusSeam r j n p q ν true x y ∈ r.seams j p ν ∧
      minusSeam r j n p q ν true x y ∈ r.seams j p ν := by
  intro r
  let R := a.R j
  let P := exchange R (n+1) true x.field y.field
  let Q := exchange R (n+1) true y.field x.field
  obtain ⟨xs,_,xt,z,⟨zs,zo,zt,col,_⟩,core,inner,_⟩ := hx
  obtain ⟨hy,yo,yt⟩ := hy
  have empty : y.core = ∅ := hy.1.1.2.1 yo
  have st : Stitch a U j p q ν z x P :=
    ⟨c,zs,zo,zt,xs,xt,fun i m => (show P i = x.field i from exchanged_inner hw true _ _ i m).trans
      (inner i m),exchanged_outer R n true _ _,fp,mp⟩
  constructor
  · rw [plusSeam,ite_eq_left rfl,core]
    exact st.old_periodic ref br d col persist
  rw [minusSeam,ite_eq_left rfl,empty]
  exact (last_complete (Z := Q) c sm fine hy.1 yo yt (exchanged_inner hw true _ _)
    (exchanged_outer R n true _ _) fq mq).1

end Orient.Swap.Str
