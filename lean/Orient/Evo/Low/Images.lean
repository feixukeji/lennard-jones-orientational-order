import Orient.Evo.Low.Linear

noncomputable section
open LJ LJ.Local Set
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {r : Run} {j : ℕ} {p : Period}

def imagePoint (p : Period) (S : Config) (v : p.central S × Lattice) :=
  v.1.val+p.shift v.2

lemma point_eq {S : Config} (a b : p.central S × Lattice)
    (e : imagePoint p S a = imagePoint p S b) : a = b := by
  have d : a.2 = b.2 := p.unique_shift (y := imagePoint p S a)
    (by rw [imagePoint,add_sub_cancel_right]; exact a.1.property.2)
    (by rw [e,imagePoint,add_sub_cancel_right]; exact b.1.property.2)
  rw [imagePoint,imagePoint,d,add_left_inj] at e
  exact Prod.ext (Subtype.ext e) d

lemma image_range (p : Period) (S : Config) : range (imagePoint p S) = (p.lift S).val := by
  ext y
  simp only [Period.lift,mem_iUnion,mem_range]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,a.1.property,a.2,add_comm _ _⟩
  rintro ⟨x,hx,v,rfl⟩
  exact ⟨(⟨x,hx⟩,v),add_comm _ _⟩

lemma image_sum {S : Config} {X : Patch} (inj : Function.Injective X)
    (rng : (p.lift S).val = range X) (w : p.central S) (z : Lattice) (base : w.val = X z)
    (f : Plane → ℝ) :
    ∑' a : {a : p.central S × Lattice // a ≠ (w,0)}, f (imagePoint p S a.val) =
      ∑' v : {v : Lattice // v ≠ 0}, f (X (z+v.val)) := by
  let Y := imagePoint p S
  have ji : Function.Injective Y := fun a b => point_eq a b
  have ex (v : Lattice) : ∃ a, Y a = X (z+v) := by
    change X (z+v) ∈ range (imagePoint p S)
    rw [image_range,rng]
    exact ⟨_,rfl⟩
  choose e he using ex
  have bij : Function.Bijective e := by
    constructor
    · intro v u h
      exact add_left_cancel (inj ((he v).symm.trans ((congrArg Y h).trans (he u))))
    intro a
    have t : Y a ∈ range X := by rw [← rng,← image_range]; exact ⟨a,rfl⟩
    obtain ⟨v,hv⟩ := t
    exact ⟨v-z,ji (by rw [he,add_sub_cancel,hv])⟩
  let E := Equiv.ofBijective e bij
  have e0 : E 0 = (w,0) :=
    ji (by change Y (e 0) = _; rw [he,add_zero,← base]; simp [Y,imagePoint,p.shift_zero])
  let d : {v : Lattice // v ≠ 0} ≃ {a : p.central S × Lattice // a ≠ (w,0)} :=
    E.subtypeEquiv fun v => by rw [← e0]; exact not_congr E.injective.eq_iff.symm
  rw [← d.tsum_eq]
  exact tsum_congr fun v => congrArg f (he v.val)

lemma central_equiv {ι : Type} [Fintype ι] {y : ι → Plane}
    (card : (physical p y).card = Fintype.card ι) :
    ∃ e : ι ≃ p.central (points (physical p y)), ∀ i, (e i).val = p.wrap (y i) := by
  let z := fun i => (p.wrap (y i),(∅:Bits))
  have mem (i) : p.wrap (y i) ∈ p.central (points (physical p y)) :=
    ⟨⟨z i,Finset.mem_image_of_mem _ (Finset.mem_univ i),rfl⟩,(p.wrap_spec _).1⟩
  let e := fun i => (⟨_,mem i⟩ : p.central (points (physical p y)))
  have inj : InjOn z ↑(Finset.univ : Finset ι) := by
    apply Finset.card_image_iff.mp
    rw [Finset.card_univ]
    exact card
  refine ⟨Equiv.ofBijective e ⟨?_,?_⟩,fun _ => rfl⟩
  · intro i k d
    exact inj (Finset.mem_univ i) (Finset.mem_univ k) (Prod.ext (congrArg Subtype.val d) rfl)
  rintro ⟨v,⟨⟨x,hx,rfl⟩,_⟩⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i,rfl⟩

abbrev Nonzero := {v : Lattice // v ≠ 0}

variable [NeZero (r.a.M j)] {u : Field (r.a.M j)} {x : Plane}

lemma net_vector (p : Period) (u : Field (r.a.M j)) (x : Plane) (z v : Lattice) :
    net r j p u x (z+v) - net r j p u x z =
      rotP p.angle (rel r.a (r.spacing j) u (red (r.a.M j) z) v) := by
  rw [net,net,← map_sub,add_sub_add_comm,triPoint_sub,add_sub_cancel_left,red_add,
    ← smul_sub,add_sub_add_right_eq_sub]
  simp only [rel,Pi.add_apply,Pi.smul_apply,delta,periodic_eq]

theorem energy_images (ref : r.reference j p) (inj : Function.Injective (net r j p u x))
    (card : (physical p (placeField r j p u x)).card = r.a.M j ^ 2) :
    p.energy r.a.w.m r.a.w.n (points (physical p (placeField r j p u x))) =
      (1/2:ℝ) * ∑ i, ∑' v : Nonzero, V r.a (rel r.a (r.spacing j) u i v.val) := by
  let y := placeField r j p u x
  let S := points (physical p y)
  obtain ⟨e,he⟩ := central_equiv (p := p) (y := y)
    (by simpa only [Index,Fintype.card_prod,Fintype.card_fin,← pow_two] using card)
  rw [Period.energy,← e.tsum_eq,tsum_fintype]
  apply congrArg
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨z,hz,eq⟩ := wrap_index ref u x i
  have b := (he i).trans eq
  have g := image_sum (S := S) inj (support_net ref u x) (e i) z b
    (fun q => V r.a ((e i).val - q))
  refine g.trans (tsum_congr fun v => ?_)
  simp only [V,b,norm_sub_rev (net r j p u x z),net_vector,hz,LinearIsometryEquiv.norm_map]

end Orient.Evo.Low
