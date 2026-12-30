import Order.VolumeConvolution

/-! The two centres need not be in the same fundamental domain. Recenter
the whole plane patch by a period translation before using an isometry. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Swap.End

def fitsAt (p : Period) (z : Plane) (C : Cloud) :=
  ∀ x ∈ C, ‖x.1-z‖ ≤ 3*p.L/10

def room (p : Period) (z : Plane) (C : Cloud) :=
  ∀ x ∈ C, ‖x.1-z‖ ≤ 26*p.L/100

namespace Aligned

variable {a : Params} {j : ℕ} {p q : Period} {C D A X : Cloud} {z : Plane}
  {e : Plane ≃ᵢ Plane} {b : Bool} {f : Patch}

def shift (p : Period) (z : Plane) : Plane ≃ᵢ Plane := IsometryEquiv.addRight (recenter p z)

def compare (p q : Period) (z : Plane) (e : Plane ≃ᵢ Plane) :=
  (shift p z).symm.trans (e.trans (shift q (e z)))

lemma shift_centre (p : Period) (z : Plane) : shift p z z = p.fold z := by
  change z + (p.fold z-z) = p.fold z
  abel

lemma centre (p q : Period) (z : Plane) (e : Plane ≃ᵢ Plane) :
    compare p q z e (p.fold z) = q.fold (e z) := by
  have e₁ : (shift p z).symm (p.fold z) = z := by
    rw [← shift_centre]
    exact (shift p z).symm_apply_apply _
  change shift q (e z) (e ((shift p z).symm (p.fold z))) = _
  rw [e₁,shift_centre]

lemma compare_shift (p q : Period) (z : Plane) (e : Plane ≃ᵢ Plane) (x : Plane) :
    compare p q z e (shift p z x) = shift q (e z) (e x) := by
  change shift q (e z) (e ((shift p z).symm (shift p z x))) = _
  rw [IsometryEquiv.symm_apply_apply]

lemma orientation (p q : Period) (z : Plane) (he : handed e b) :
    handed (compare p q z e) b := by
  intro x y w
  obtain ⟨x,rfl⟩ := (shift p z).surjective x
  obtain ⟨y,rfl⟩ := (shift p z).surjective y
  obtain ⟨w,rfl⟩ := (shift p z).surjective w
  rw [compare_shift,compare_shift,compare_shift]
  have d (p : Period) (c u v : Plane) : shift p c u-shift p c v = u-v :=
    add_sub_add_right_eq_sub u v (recenter p c)
  simp only [d]
  exact he _ _ _

lemma down_shift (p : Period) (z : Plane) (X : Cloud) :
    down p (act (shift p z) X) = down p X := by
  rw [down_rep,act,Finset.image_image,down_rep]
  refine Finset.image_congr fun x _ => Prod.ext ?_ rfl
  change p.wrap (x.1+recenter p z) = p.wrap x.1
  rw [shift_repr,Swap.Jet.wrap_periodic]

lemma compare_act (p q : Period) (z : Plane) (e : Plane ≃ᵢ Plane) (X : Cloud) :
    act (compare p q z e) (act (shift p z) X) = act (shift q (e z)) (act e X) := by
  unfold act
  rw [Finset.image_image,Finset.image_image]
  exact Finset.image_congr fun x _ => Prod.ext (compare_shift p q z e x.1) rfl

lemma place (h : fitsAt p z C) : Placed p (p.fold z) (act (shift p z) C) := by
  refine ⟨p.fold_mem _,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  change ‖shift p z y.1-p.fold z‖ ≤ _
  rw [← shift_centre,← dist_eq_norm,IsometryEquiv.dist_eq,dist_eq_norm]
  exact h _ hy

lemma small (h : room p z C) : fitsAt p z C :=
  fun x hx => (h x hx).trans (by linarith [p.pos])

lemma sub (h : room p z C) (s : D ⊆ C) : room p z D := fun _ m => h _ (s m)

lemma neighborhood (h : room p z C) {w : Plane} (near : ‖w-z‖ ≤ 4*p.L/100) :
    fitsAt p w C := by
  intro x hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
  rw [norm_sub_rev z]
  linarith [h x hx]

lemma band_axis (b : Bool) (a : Params) (j : ℕ) (v : Lattice) :
    axis b v ∈ band a j ↔ v ∈ band a j := by
  cases b
  · rfl
  simp [axis,band,rad]
  tauto

lemma twist_lab (h : f ∈ labels a j C) (e : Plane ≃ᵢ Plane) (b : Bool) :
    twist a j e b f ∈ labels a j (act e C) := by
  refine ⟨fun v hv w hw eq => ?_,fun v hv => ?_,fun _ hv => ite_eq_right hv⟩
  · simp only [twist,ite_eq_left hv,ite_eq_left hw] at eq
    have i := h.1 ((band_axis ..).mpr hv) ((band_axis ..).mpr hw) (e.injective eq)
    exact (show Function.Involutive (axis b) from StarTransport.axis_inv b).injective i
  obtain ⟨x,hx,ex⟩ := h.2.1 _ ((band_axis b a j v).mpr hv)
  exact ⟨point e x,(point_mem ..).mpr hx,(ite_eq_left hv).trans (congrArg e ex)⟩

lemma label_shift (p : Period) (a : Params) (j : ℕ) (z : Plane) (f : Patch) :
    repLabel a j p (twist a j (shift p z) false f) = repLabel a j p f := by
  funext i
  by_cases hi : i ∈ band a j
  · simp only [repLabel,twist,ite_eq_left hi]
    change p.wrap (f i + recenter p z) = p.wrap (f i)
    rw [shift_repr,Swap.Jet.wrap_periodic]
  simp [repLabel,hi]

lemma label_compare (p q : Period) (a : Params) (j : ℕ) (z : Plane)
    (e : Plane ≃ᵢ Plane) (b : Bool) (f : Patch) :
    repLabel a j q (twist a j (compare p q z e) b (twist a j (shift p z) false f)) =
      repLabel a j q (twist a j e b f) := by
  rw [← label_shift q a j (e z) (twist a j e b f)]
  refine congrArg (repLabel a j q) (funext fun i => ?_)
  by_cases hi : i ∈ band a j
  · have eq (v : Lattice) : axis false v = v := rfl
    simp only [twist,ite_eq_left hi,eq,ite_eq_left ((band_axis b a j i).mpr hi),compare_shift]
  exact (ite_eq_right hi).trans (ite_eq_right hi).symm

lemma up_down_shift (h : fitsAt p z X) :
    Swap.up p (p.fold z) (down p X) = act (shift p z) X := by
  rw [Swap.up,down_rep,Finset.image_image]
  exact Finset.image_congr fun i hi => Prod.ext (short_lift (h i hi)) rfl

lemma local_eq (a : Params) (V : ℕ → Correction) (j : ℕ)
    (hp : fitsAt p z C) (ha : fitsAt p z A) (f : Patch) :
    localH a V j p (channelAt a j p z C f) (down p A) =
      localEnergy a (V j) j (p.fold z) (act (shift p z) C) (act (shift p z) A) := by
  rw [← up_down_shift hp,← up_down_shift ha]
  rfl

lemma local_match {U : Correction} (v : a.Valid) (reg : Regular a.η (a.minL j) ((run a U).U j))
    (hr : 0 < a.R j) (hp : fitsAt p z (C ∪ A)) (hq : fitsAt q (e z) (act e (C ∪ A)))
    (sep : separated none a.η (C ∪ A)) (f g : Patch) :
    let r := run a U
    r.localH j p (channelAt a j p z C f) (down p A) =
      r.localH j q (channelAt a j q (e z) (act e C) g) (down q (act e A)) := by
  intro r
  have sep' (h : Plane ≃ᵢ Plane) : separated none a.η (act h C ∪ act h A) := by
    rw [← act_join]
    intro x hx y hy ne
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
    change a.η < ‖h x.1-h y.1‖
    rw [← dist_eq_norm,h.dist_eq,dist_eq_norm]
    exact sep x hx' y hy' fun eq => ne (by rw [eq])
  rw [act_join] at hq
  have h := local_image reg v.2.2.1 hr (compare p q z e) (p.fold z) (sep' (shift p z))
  rw [centre,compare_act,compare_act] at h
  exact (local_eq a r.U j (fun _ hx => hp _ (Finset.mem_union_left _ hx))
    (fun _ hx => hp _ (Finset.mem_union_right _ hx)) f).trans (h.symm.trans
      (local_eq a r.U j (fun _ hx => hq _ (Finset.mem_union_left _ hx))
        (fun _ hx => hq _ (Finset.mem_union_right _ hx)) g).symm)

end Aligned
end Orient.Evo.Volume
