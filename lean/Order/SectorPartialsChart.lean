import Order.SectorPartialsWords
import Order.SectorSpaceGraph

/-! Coordinate changes between a labelled sector and motions of a cloud.
The representatives are chosen at the base tuple only. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.SectorPartials
open Concrete Swap.Jet SectorSpace

variable {r : Run} {j k n : ℕ} {p : Period} {x : Sector k} {σ : Fin k → Bits}
  {X : Cloud} {w : Cloud → ℝ} {M : ℝ}

def cloud (p : Period) (σ : Fin k → Bits) (x : Sector k) : Cloud :=
  Finset.univ.image fun i => (p.wrap (x i), σ i)

private lemma wrapped_sep (hx : x ∈ domain r p k) (i l : Fin k) (ne : i ≠ l) :
    r.a.η < sepDist p (p.wrap (x i)) (p.wrap (x l)) :=
  (near_sep (hx i l ne)).self_of_nhds

lemma cloud_valid (hx : x ∈ domain r p k) (hσ : coloured r j σ) :
    r.sectorOK j p (cloud p σ x) := by
  constructor
  · intro a ha b hb ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hb
    exact wrapped_sep hx i l (fun e => ne (by rw [e]))
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨wrap_mem .., hσ i⟩

lemma distinct (hη : 0 < r.a.η) (hx : x ∈ domain r p k) :
    Function.Injective (p.wrap ∘ x) := by
  intro i l eq
  by_contra ne
  have h := (hη.trans (wrapped_sep hx i l ne)).trans_le (Swap.sep_norm p _ _)
  change p.wrap (x i) = p.wrap (x l) at eq
  rw [eq, sub_self, norm_zero] at h
  exact lt_irrefl _ h

lemma cloud_card (hη : 0 < r.a.η) (hx : x ∈ domain r p k) (σ : Fin k → Bits) :
    (cloud p σ x).card = k := by
  unfold cloud
  rw [Finset.card_image_of_injective _ (fun _ _ e => distinct hη hx (congrArg Prod.fst e))]
  simp

-- Only the evaluation at the original representative changes, even if a
-- particle crosses the boundary of the fundamental domain.
def record (p : Period) (x y : Sector k) (z : Plane) : Plane :=
  if h : ∃ i, p.wrap (x i) = z then z + (y h.choose - x h.choose) else z

lemma record_cont (p : Period) (x : Sector k) : Continuous (record p x) := by
  refine continuous_pi fun z => ?_
  by_cases h : ∃ i, p.wrap (x i) = z
  · simp only [record, dite_eq_left h]
    exact continuous_const.add ((continuous_apply _).sub continuous_const)
  simp only [record, dite_eq_right h]
  exact continuous_const

lemma record_apply (hi : Function.Injective (p.wrap ∘ x)) (y : Sector k) (i : Fin k) :
    record p x y (p.wrap (x i)) = p.wrap (x i) + (y i - x i) := by
  have h : ∃ l, p.wrap (x l) = p.wrap (x i) := ⟨i, rfl⟩
  rw [record, dite_eq_left h, hi h.choose_spec]

lemma record_line (hi : Function.Injective (p.wrap ∘ x)) (a : Axis k)
    (y : Sector k) (t : ℝ) :
    record p x (Concrete.line y a.1 a.2 t) =
      Swap.Jet.line (record p x y) (p.wrap (x a.1), a.2) t := by
  funext z
  by_cases e : z = p.wrap (x a.1)
  · subst z
    simp only [Swap.Jet.line, Function.update_self, record_apply hi, Concrete.line]
    abel
  simp only [Swap.Jet.line, Function.update_of_ne e, record]
  split
  next h =>
    have ne : h.choose ≠ a.1 := fun eq => e (h.choose_spec.symm.trans (by rw [eq]))
    rw [Concrete.line, Function.update_of_ne ne]
  rfl

lemma record_move (hi : Function.Injective (p.wrap ∘ x)) (σ : Fin k → Bits)
    (y : Sector k) : Run.move p (record p x y) (cloud p σ x) = cloud p σ y := by
  rw [Run.move, cloud, Finset.image_image, cloud]
  refine Finset.image_congr fun i _ => Prod.ext ?_ rfl
  change p.wrap (record p x y (p.wrap (x i))) = p.wrap (y i)
  obtain ⟨v, hv⟩ := (p.wrap_spec (x i)).2
  rw [record_apply hi, show p.wrap (x i) + (y i - x i) = y i + p.shift (-v) by
    rw [p.shift_neg]
    nth_rw 2 [hv]
    abel]
  exact wrap_periodic ..

lemma tuple_data (hη : 0 < r.a.η) (hx : x ∈ domain r p k)
    (h : WordData (cloud p σ x) M n (fun u => w (Run.move p u (cloud p σ x)))) :
    Data M x n (readSector p σ w) := by
  have hi := distinct hη hx
  have eq : readSector p σ w =
      (fun u => w (Run.move p u (cloud p σ x))) ∘ record p x := by
    funext y
    rw [Function.comp_apply, record_move hi]
    rfl
  rw [eq]
  refine pull _ (record_cont p x).continuousAt ?_ ?_ h
  · funext z
    simp [record]
  intro a
  exact ⟨(p.wrap (x a.1), a.2),
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a.1), rfl⟩, record_line hi a⟩

-- In the other direction we evaluate a motion at the enumerated sites.
private lemma motion_eq (e : Fin k ≃ X) (p : Period) (u : Map) :
    Run.move p u X = cloud p (fun i => (e i).val.2) (fun i => u (e i).val.1) := by
  ext b
  rw [Run.move, cloud, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e.symm ⟨z, hz⟩, Finset.mem_univ _, by rw [e.apply_symm_apply]⟩
  rintro ⟨i, _, rfl⟩
  exact ⟨_, (e i).property, rfl⟩

private lemma motion_line (hi : Function.Injective x) (i : Fin k) (d : Fin 2)
    (u : Map) (t : ℝ) :
    (fun l => Swap.Jet.line u (x i, d) t (x l)) = Concrete.line (u ∘ x) i d t := by
  funext l
  by_cases h : l = i
  · subst l
    simp only [Swap.Jet.line, Concrete.line, Function.update_self, Function.comp_apply]
  simp only [Swap.Jet.line, Concrete.line, Function.update_of_ne (hi.ne h),
    Function.update_of_ne h, Function.comp_apply]

lemma cloud_data (hη : 0 < r.a.η) (hX : r.sectorOK j p X) (h : sectorBound r j p w M) :
    WordData X M 7 (fun u => w (Run.move p u X)) := by
  let e := X.equivFin.symm
  let x : Sector X.card := fun i => (e i).val.1
  let σ := fun i => (e i).val.2
  have hi : Function.Injective x := fun i l he => e.injective (Subtype.ext
    (p.separated_proj hη.le hX.1 (e i).property (e l).property he))
  have hx : x ∈ domain r p X.card := fun i l ne =>
    hX.1 _ (e i).property _ (e l).property (fun eq => ne (e.injective (Subtype.ext eq)))
  obtain ⟨smooth, bound⟩ := h.2 X.card x σ hx (fun i => (hX.2 _ (e i).property).2)
  let E : Map → Sector X.card := fun u => u ∘ x
  have cont : Continuous E := continuous_pi fun i => continuous_apply (x i)
  have eq : (fun u => w (Run.move p u X)) = readSector p σ w ∘ E :=
    funext fun u => congrArg w (motion_eq e p u)
  rw [eq]
  refine push E cont.continuousAt rfl ?_ (of_bound (n := 7) smooth bound)
  rintro ⟨z, d⟩ ⟨b, hb, he⟩
  let i := e.symm ⟨b, hb⟩
  have ez : x i = z := by simpa only [x, i, e.apply_symm_apply] using he
  subst z
  exact ⟨(i, d), motion_line hi i d⟩

end Orient.Evo.SectorPartials
