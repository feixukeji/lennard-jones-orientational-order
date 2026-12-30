import Orient.Swap.Loc.Bounds
import Mathlib.MeasureTheory.Function.Floor

/-! Measurability in the centre for fixed particles. On each of countably
many choices of central lifts, only the position cutoffs vary. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {l : ℕ → ℝ} {i : ℕ} {p : Period} {X A C : Cloud}
  {f : Patch} {z w : Plane}

def liftIndex (p : Period) (x z : Plane) : Lattice :=
  let d := (rotP p.angle).symm (x-z)
  (⌊(d 0-d 1/Real.sqrt 3)/p.L+1/2⌋,⌊2*d 1/Real.sqrt 3/p.L+1/2⌋)

lemma index_meas (p : Period) (x : Plane) : Measurable (liftIndex p x) := by
  unfold liftIndex
  refine Measurable.prodMk (Measurable.floor ?_) (Measurable.floor ?_) <;>
    apply Continuous.measurable <;> fun_prop

lemma measurable_slices {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {g : Plane → ι} (hg : Measurable g) (F : Plane → Plane → ℝ)
    (hf : ∀ w, Continuous (F w)) (eq : ∀ z w, g z = g w → F z z = F w z) :
    Measurable (fun z => F z z) := by
  let H := fun x : Plane × ι => F (Function.invFun g x.2) x.1
  have m : Measurable H := measurable_from_prod_countable_left fun y =>
    (hf (Function.invFun g y)).measurable
  have e : (fun z => F z z) = H ∘ (fun z => (z,g z)) := by
    ext z
    exact eq z _ (Function.invFun_eq ⟨z,rfl⟩).symm
  rw [e]
  exact m.comp (measurable_id.prodMk hg)

lemma label_lifts (hf : f ∈ labels a i C)
    (h : ∀ x ∈ insert (0:Plane) ((C ∪ A).image Prod.fst), liftAt p z x = liftAt p w x) :
    liftAt p z ∘ f = liftAt p w ∘ f := by
  ext1 v
  apply h
  by_cases hv : v ∈ band a i
  · obtain ⟨x,hx,e⟩ := hf.2.1 v hv
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,Finset.mem_union_left _ hx,e.symm⟩)
  rw [hf.2.2 v hv]
  exact Finset.mem_insert_self ..

lemma completions_lifts (e : liftAt p z ∘ f = liftAt p w ∘ f)
    (h : ∀ x ∈ C ∪ A, liftAt p z x.1 = liftAt p w x.1) :
    completions a i p (z,C,f) A true = completions a i p (w,C,f) A true := by
  have pol (x) (hx : x ∈ C ∪ A) :
      x.1 ∈ polygon a i p (z,C,f) ↔ x.1 ∈ polygon a i p (w,C,f) := by
    simp only [polygon,mem_ofPred_eq,e,h x hx]
  ext1 Y
  simp only [completions,mem_ofPred_eq]
  have one : (∀ x ∈ A, x.1 ∈ polygon a i p (z,C,f)) ↔
      (∀ x ∈ A, x.1 ∈ polygon a i p (w,C,f)) :=
    forall_congr' fun x => forall_congr' fun hx => pol _ (Finset.mem_union_right C hx)
  have two : (∀ x ∈ C, x.1 ∈ p.domain ∧ x.1 ∉ polygon a i p (z,C,f)) ↔
      (∀ x ∈ C, x.1 ∈ p.domain ∧ x.1 ∉ polygon a i p (w,C,f)) :=
    forall_congr' fun x => forall_congr' fun hx =>
      and_congr_right' (not_congr (pol _ (Finset.mem_union_left A hx)))
  have three (v) : liftAt p z (f v) = liftAt p w (f v) := congrFun e v
  simp only [one,two,three,Bool.true_eq_false,false_implies, true_and]
  repeat' apply and_congr_right'
  apply and_congr_left'
  refine forall_congr' fun v => forall_congr' fun _ => exists_congr fun x => and_congr_right fun hx => ?_
  rw [h x hx]

def centreTerm (a : Params) (l : ℕ → ℝ) (i : ℕ) (p : Period) (C A : Cloud)
    (f : Patch) (w z : Plane) (Y : Patch) :=
  let R := a.R i
  let V := patch R true
  let ν : Channel := (w,C,f)
  let S := support p (C ∪ A)
  let t := centre R p ν
  let Q := rotP (angle R p ν)
  (∏ v ∈ V.filter (· ∈ band a i), cap (K₀ a*R) ‖Y v-z‖) *
    (∏ v ∈ V, Concrete.star S (l i) (a.τ/2) a.τ 1.3 (Y v) (fun k => Y (v+LJ.Local.eu k))) *
    (regularity a i Y (motion R (l i) p ν) *
      (cap (l i/100) (frob (matrix R p ν - (Q !₂[l i,0],Q !₂[0,l i]))) *
       cap (a.cz*R) ‖z-t‖ * (1 - ∏ x ∈ C ∪ A,
        (1-cap (a.cz*R) ‖liftAt p w x.1-t‖ * trigger a (l i) i S x))))

def frozenWeight (a : Params) (l : ℕ → ℝ) (i : ℕ) (p : Period) (C A : Cloud)
    (f : Patch) (w z : Plane) :=
  max 0 (∑' Y : completions a i p (w,C,f) A true, centreTerm a l i p C A f w z Y.val)

lemma weight_frozen (e : liftAt p z ∘ f = liftAt p w ∘ f)
    (h : ∀ x ∈ C ∪ A, liftAt p z x.1 = liftAt p w x.1) :
    frozenWeight a l i p C A f z z = frozenWeight a l i p C A f w z := by
  have block_eq (d) : block (a.R i) p (z,C,f) d = block (a.R i) p (w,C,f) d :=
    congrArg (fun g : Patch => mean (Concrete.box (a.R i/16))
      fun u => g (u + (21*a.R i/4 : ℕ) • d)) e
  have t : centre (a.R i) p (z,C,f) = centre (a.R i) p (w,C,f) := by
    simp only [centre,block_eq]
  have m : matrix (a.R i) p (z,C,f) = matrix (a.R i) p (w,C,f) := by
    simp only [Concrete.matrix,block_eq]
  rw [frozenWeight,frozenWeight,completions_lifts e h]
  apply congrArg (max (0:ℝ))
  refine tsum_congr fun Y => ?_
  have mo : motion (a.R i) (l i) p (z,C,f) = motion (a.R i) (l i) p (w,C,f) := by
    ext1 v
    simp only [motion,angle,t,m]
  simp only [centreTerm,mo,angle,t,m]
  congr 4
  apply Finset.prod_congr rfl
  intro x hx
  rw [h x hx]

lemma cap_cont (b : ℝ) : Continuous (cap b) := by
  have c : Continuous step01 := by rw [step_smooth]; exact Real.smoothTransition.continuous
  exact c.comp (by fun_prop : Continuous fun x : ℝ => (2*b-x)/(2*b-b))

lemma frozen_cont (w : Plane) : Continuous (frozenWeight a l i p C A f w) := by
  let _ := fintypeOfFinsetCardLe _ (completion_count (a := a) (j := i)
    (p := p) (ν := (w,C,f)) (A := A) (o := true))
  unfold frozenWeight
  simp only [tsum_fintype]
  refine continuous_const.max (continuous_finsetSum _ fun Y _ => ?_)
  unfold centreTerm
  dsimp only
  refine Continuous.mul (Continuous.mul (continuous_finsetProd _ fun v _ =>
    (cap_cont _).comp (by fun_prop : Continuous fun z => ‖Y.val v-z‖)) continuous_const)
      (continuous_const.mul ((continuous_const.mul ?_).mul continuous_const))
  exact (cap_cont _).comp (by fun_prop : Continuous fun z => ‖z-centre (a.R i) p (w,C,f)‖)

lemma weight_meas (hf : f ∈ labels a i C) :
    Measurable (fun z => weight a l i p (z,C,f) A true) := by
  let S := insert (0:Plane) ((C ∪ A).image Prod.fst)
  let g := fun (z : Plane) (x : S) => liftIndex p x.val z
  have mg : Measurable g := Measurable.of_eval fun x => index_meas p x.val
  refine measurable_slices mg (frozenWeight a l i p C A f) frozen_cont fun z w e => ?_
  have h : ∀ x ∈ S, liftAt p z x = liftAt p w x := fun x hx =>
    congrArg (fun d => x-p.shift d) (congrFun e ⟨x,hx⟩)
  exact weight_frozen (label_lifts hf h) fun x hx =>
    h _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))

theorem prelim_meas (a : Params) (l : ℕ → ℝ) (i : ℕ) (p : Period) (X : Cloud) :
    Measurable (fun z => prelim a l i p z X) := by
  unfold prelim total
  refine Finset.measurable_fun_sum _ fun A _ => ?_
  let _ := finite_labels a i (keepBits (a.topBit i) X \ A)
  let _ := Fintype.ofFinite (labels a i (keepBits (a.topBit i) X \ A))
  simp only [tsum_fintype]
  exact Finset.measurable_fun_sum _ fun f _ => weight_meas f.property

end Orient.Swap
