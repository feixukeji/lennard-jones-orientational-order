import Order.VolumeSceneDefs

/-! Covariance of the local energy under translations and orthogonal
changes of coordinates. Only separated values of the plane correction
occur on the support of the integration kernel. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Dyn

def point (e : Plane ≃ᵢ Plane) (x : Particle) : Particle := (e x.1,x.2)

lemma point_inj (e : Plane ≃ᵢ Plane) : Function.Injective (point e) :=
  fun _ _ h => Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

lemma point_mem (e : Plane ≃ᵢ Plane) (x : Particle) (X : Cloud) :
    point e x ∈ act e X ↔ x ∈ X := by
  change point e x ∈ X.image (point e) ↔ _
  rw [Finset.mem_image]
  exact ⟨fun ⟨_,m,h⟩ => point_inj e h ▸ m,fun m => ⟨_,m,rfl⟩⟩

lemma act_join (e : Plane ≃ᵢ Plane) (C A : Cloud) :
    act e (C ∪ A) = act e C ∪ act e A := Finset.image_union ..

lemma act_undo (e : Plane ≃ᵢ Plane) (X : Cloud) : act e.symm (act e X) = X := by
  change (X.image (point e)).image (point e.symm) = X
  rw [Finset.image_image]
  have eq : point e.symm ∘ point e = id := by
    funext i
    exact Prod.ext (e.symm_apply_apply i.1) (show i.2 = i.2 from rfl)
  rw [eq,Finset.image_id]

variable {a : Params} {V : Correction} {L : ℝ} {C A I : Cloud} {R : ℕ} {z : Plane}

lemma plane_image (reg : Regular a.η L V) (e : Plane ≃ᵢ Plane)
    (sep : separated none a.η I) :
    planeH a V (act e I) = planeH a V I := by
  rw [Swap.plane_eq,Swap.plane_eq,show V none (act e I) = V none I from reg.2.1 I sep e]
  change -a.β/2 * Swap.interaction (Swap.plainPair a.w) (I.image (point e)) (I.image (point e))
    + V none I = _
  simp only [Swap.interaction,Finset.sum_image (point_inj e).injOn,Swap.plainPair,
    point,← dist_eq_norm,e.dist_eq]

lemma displace_image (e : Plane ≃ᵢ Plane) (z : Plane) (R : ℕ) (x : Particle) (u : Plane) :
    displace R (e z) (point e x) (e.toRealLinearIsometryEquiv u) = point e (displace R z x u) := by
  refine Prod.ext ?_ rfl
  simp only [point,displace]
  refine (show _ - e z = _ - e z → _ from sub_left_inj.mp) ?_
  rw [← StarTransport.linear_part e z (z + _ + u),
    add_sub_right_comm (z+_) u z,add_sub_cancel_left,map_add,map_smul,StarTransport.linear_part]
  abel

lemma move_cloud (e : Plane ≃ᵢ Plane) (I : Cloud) :
    ∃ E : I ≃ ↥(act e I), ∀ i, (E i).val = point e i.val := by
  refine ⟨Equiv.ofBijective (fun i => ⟨_,(point_mem e i.val I).mpr i.property⟩) ⟨?_,?_⟩,
    fun _ => rfl⟩
  · exact fun _ _ h => Subtype.ext (point_inj e (congrArg Subtype.val h))
  rintro ⟨x,hx⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨⟨i,hi⟩,rfl⟩

lemma conv_image (reg : Regular a.η L V) (η : 0 < a.η) (hr : 0 < R)
    (e : Plane ≃ᵢ Plane) (z : Plane) (sep : separated none a.η (C ∪ A)) :
    convolve a V R (e z) (act e C) (act e A) = convolve a V R z C A := by
  let I := C ∪ A
  let J := act e I
  let Q := e.toRealLinearIsometryEquiv
  obtain ⟨E,ee⟩ := move_cloud e I
  let W := MeasurableEquiv.piCongrRight (fun _ : I => Q.toMeasurableEquiv)
  let P := MeasurableEquiv.piCongrLeft (fun _ : J => Plane) E
  let G := W.trans P
  have m : MeasurePreserving W volume volume :=
    volume_preserving_pi (f := fun _ : I => Q) fun _ => Q.measurePreserving
  have mp : MeasurePreserving G volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : J => Plane) E).comp m
  have left : convolve a V R (e z) (act e C) (act e A) =
      ∫ u : J → Plane, convAt a V R (e z) Subtype.val J (act e C) u := by
    unfold convolve
    rw [← act_join]
    rfl
  rw [left,← mp.integral_comp G.measurableEmbedding]
  change _ = ∫ u : I → Plane, convAt a V R z Subtype.val I C u
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  have ev (i) : G u (E i) = Q (u i) :=
    Equiv.piCongrLeft_apply_apply (P := fun _ : J => Plane) E (W u) i
  have density : densityAt a R (G u) = densityAt a R u := by
    unfold densityAt
    dsimp only
    rw [← E.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ev]
    simp only [kernel,Q.norm_map]
  change convAt a V R (e z) Subtype.val J (act e C) (G u) = _
  rw [convAt,convAt,density]
  by_cases off : densityAt a R u = 0
  · rw [off,zero_mul,zero_mul]
  have map (B : Cloud) : perturbed R (e z) Subtype.val (act e B) (G u) =
      act e (perturbed R z Subtype.val B u) := by
    ext x
    simp only [perturbed,act,Finset.image_image,Finset.mem_image,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,mj⟩
      obtain ⟨i,rfl⟩ := E.surjective j
      rw [ee] at hj
      rw [ee,ev] at mj
      exact ⟨i,(point_mem e i.val B).mp (Finset.mem_image.mpr hj),
        (displace_image e z R i.val (u i)).symm.trans mj⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨E i,by rw [ee]; exact ⟨_,hi,rfl⟩,
      by rw [ee,ev]; exact displace_image e z R i.val (u i)⟩
  have eq (B : Cloud) :
      planeH a V (perturbed R (e z) Subtype.val (act e B) (G u)) =
        planeH a V (perturbed R z Subtype.val B u) := by
    rw [map]
    exact plane_image reg e (dilated_sep η hr sep off _)
  exact congrArg (densityAt a R u * ·) (congrArg₂ (· - ·) (eq I) (eq C))

def localEnergy (a : Params) (V : Correction) (j : ℕ) (z : Plane) (C A : Cloud) :=
  average C (fun x => cap (3*K₀ a*a.R j) ‖x.1-z‖) fun B => convolve a V (a.R j) z B A

theorem local_image (reg : Regular a.η L V) (η : 0 < a.η) {j : ℕ} (hr : 0 < a.R j)
    (e : Plane ≃ᵢ Plane) (z : Plane) (sep : separated none a.η (C ∪ A)) :
    localEnergy a V j (e z) (act e C) (act e A) = localEnergy a V j z C A := by
  have inj := point_inj e
  unfold localEnergy Concrete.average
  rw [show act e C = C.image (point e) from rfl]
  rw [Finset.powerset_image,Finset.sum_image (Finset.image_injOn_powerset_of_injOn inj.injOn)]
  refine Finset.sum_congr rfl fun B hb => congrArg₂ (· * ·) ?_ ?_
  · rw [Finset.prod_image inj.injOn]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    split
    next h =>
      rw [ite_eq_left ((point_mem e i B).mp h)]
      simp only [point,← dist_eq_norm,e.dist_eq]
    next h =>
      rw [ite_eq_right (mt (point_mem e i B).mpr h)]
      simp only [point,← dist_eq_norm,e.dist_eq]
  have sub := Finset.union_subset_union (Finset.mem_powerset.mp hb) (Finset.Subset.refl A)
  exact conv_image reg η hr e z (fun _ hx _ hy => sep _ (sub hx) _ (sub hy))

end Orient.Evo.Volume
