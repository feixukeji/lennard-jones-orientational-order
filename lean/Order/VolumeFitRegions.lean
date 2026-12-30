import Order.VolumeFitEdges

/-! The strip lists include both orientations with multiplicity. For the
wall tests only the translated stencil, not the whole padded chart, is read. -/
noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Evo.Volume.Fit
open Concrete Swap.Jet.OldTest

variable {a : Params} {j k R : ℕ} {l : ℝ} {b : Bool}
  {e : Plane ≃ᵢ Plane} {Q : Plane ≃ₗᵢ[ℝ] Plane} {X Y d g : Patch}

private lemma pairs (b : Bool) (D : Finset Lattice) :
    ([D,D.image Prod.swap].map fun S => S.image (axis b)).Perm [D,D.image Prod.swap] := by
  cases b
  · simp [show axis false = id from rfl]
  have twice' : (D.image Prod.swap).image Prod.swap = D := by
    rw [Finset.image_image]
    exact Finset.image_id
  simp only [show axis true = Prod.swap from rfl,List.map_cons,List.map_nil,twice']
  exact List.Perm.swap ..

private lemma blocks {α : Type} {L : List α} {G : α → List (Finset Lattice)}
    (h : ∀ i, ((G i).map fun S => S.image (axis b)).Perm (G i)) :
    ((L.flatMap G).map fun S => S.image (axis b)).Perm (L.flatMap G) := by
  rw [List.map_flatMap]
  exact List.Perm.flatMap_left _ fun i _ => h i

lemma rectangle_perm (b : Bool) (a : Params) (R k : ℕ) :
    ((rectangles a R k).map fun S => S.image (axis b)).Perm (rectangles a R k) := by
  unfold rectangles
  exact blocks fun _ => blocks fun _ => blocks fun _ => blocks fun _ => blocks fun _ => pairs _ _

lemma mean_image (h : Tracks R b Q d g) {D : Finset Lattice} (sub : D ⊆ patch R true) :
    mean (D.image (axis b)) g = Q (mean D d) := by
  rw [mean,mean,Finset.card_image_of_injective _ (injective b),
    Finset.sum_image (injective b).injOn,map_smul,map_sum]
  exact congrArg ((D.card:ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun _ hv => h _ (Swap.in_extended (sub hv)))

lemma rectangle_product (s : Scale a j l) (h : Tracks (a.R j) b Q d g)
    (hk : k ∈ Finset.Icc 1 (12*Nat.clog 2 (a.R j))) (c : ℝ) :
    ((rectangles a (a.R j) k).map fun D => cap c ‖mean D g‖).prod =
      ((rectangles a (a.R j) k).map fun D => cap c ‖mean D d‖).prod := by
  have perm := (rectangle_perm b a (a.R j) k).map (fun D => cap c ‖mean D g‖)
  rw [← perm.prod_eq,List.map_map]
  refine congrArg List.prod (List.map_congr_left fun D hd => ?_)
  have sub := (Rec.strip_members (Finset.mem_Icc.mp hk).1 (s.mesh_pos k hk) hd).1
  rw [Function.comp_apply,mean_image h sub,Q.norm_map]

private lemma stencil (s : Scale a j l) {v : Lattice}
    (lo : 2*a.R j ≤ rad v) (hi : 4*rad v ≤ 23*a.R j) (hk : k ≤ a.topBit j)
    (u : Lattice) (hu : hex u ≤ 4*2^k) : v + u ∈ extend (patch (a.R j) true) := by
  have bound : 32*2^k ≤ a.R j :=
    (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans s.active
  have ru : rad u ≤ 4*2^k := (le_max_left _ _).trans hu
  apply Swap.in_extended
  apply Swap.in_patch <;> simp only [rad,Prod.fst_add,Prod.snd_add] at lo hi ru ⊢ <;> omega

lemma lengths_perm (s : Scale a j l)
    (h : ∀ i ∈ extend (patch (a.R j) true), Y (axis b i) = e (X i)) {v : Lattice}
    (lo : 2*a.R j ≤ rad v) (hi : 4*rad v ≤ 23*a.R j) (hk : k ≤ a.topBit j) :
    (lengths Y (axis b v) k).Perm (lengths X v k) := by
  have eq : lengths Y (axis b v) k = lengths (e ∘ X ∘ axis b) (axis b v) k := by
    unfold lengths
    refine List.map_congr_left fun t ht => congrArg frob (Swap.test_local ?_ ht)
    intro u hu
    have near := stencil s (v := axis b v) (by rwa [radius]) (by rwa [radius]) hk u hu
    have read := h _ (extend_mem b near)
    rw [twice] at read
    exact read
  rw [eq]
  exact length_image e b X v k

private def margins (a : Params) (j : ℕ) (X : Patch) (v : Lattice) :=
  ∏ k ∈ Finset.range (a.topBit j+1), ((lengths X v k).map fun z =>
    rise 1 2 ((a.R j:ℝ)*(1-√(2^k)*z/a.b))).prod

lemma margin_product (s : Scale a j l)
    (h : ∀ i ∈ extend (patch (a.R j) true), Y (axis b i) = e (X i)) :
    let S := (patch (a.R j) true).filter (fun v => 2*a.R j ≤ rad v ∧ 4*rad v ≤ 23*a.R j)
    (∏ v ∈ S, margins a j Y v) = ∏ v ∈ S, margins a j X v := by
  intro S
  refine prod_axis (b := b) ?_ fun v hv => Finset.prod_congr rfl fun k hk => ?_
  · intro v hv
    obtain ⟨m,lo,hi⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨patch_mem b m,by rw [radius]; exact ⟨lo,hi⟩⟩
  obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp hv
  have perm := lengths_perm s h (v := v) lo hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  exact (perm.map (fun z => rise 1 2 ((a.R j:ℝ)*(1-√(2^k)*z/a.b)))).prod_eq

end Orient.Evo.Volume.Fit
