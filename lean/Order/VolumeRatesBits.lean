import Order.VolumeRatesExit

/-! Compare each bit on the plane support. The extra room between the
26% and 30% discs covers every test at every birth scale. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Rates
open Concrete Swap.End Swap.Jet

variable {a : Params} {U : Correction} {j k : ℕ} {p q : Period} {z : Plane}
  {X I C A : Cloud} {e : Plane ≃ᵢ Plane} {b : Bool} {f : Patch}

lemma birth_length (d : FlowLocal.Data a U j p) (hk : k ≤ a.topBit j) :
    let l := (run a U).spacing (birth a k)
    0 < l ∧ 10*(2^k:ℕ)*l ≤ 4*p.L/100 := by
  have ij : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  obtain ⟨pos,le⟩ := Swap.spacing_range d.valid d.spaced ij
  have pow : (2^k:ℕ) ≤ a.R j :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (Swap.bit_count (d.one j)).2
  have m : ((2^k:ℕ):ℝ) * (run a U).spacing (birth a k) ≤ (a.R j:ℝ)*K₀ a :=
    mul_le_mul (Nat.cast_le.mpr pow) le pos.le (Nat.cast_nonneg _)
  refine ⟨pos,?_⟩
  linarith only [m,d.long,p.pos]

lemma bit_plane (d : FlowLocal.Data a U j p) (hz : z ∈ p.domain)
    (h : room p z X) {x : Plane × Bits} (hx : x ∈ X) (hk : k ≤ a.topBit j) :
    let r := run a U
    r.bit p (down p X) (Swap.End.rep p x) k =
      siteBit a (r.spacing (birth a k)) k (Selection.pointsOf X) x.1 x.2 := by
  obtain ⟨pos,bound⟩ := birth_length d hk
  refine bit_local pos d.size.τ.τ.1 d.small (S := Concrete.support p (down p X))
    (x := p.wrap x.1) ?_ x.2
  intro u hu
  rw [support_at_wrap]
  apply (placed hz h).supported
  rw [add_sub_assoc]
  exact (norm_add_le _ _).trans (by linarith only [hu,bound,h x hx])

lemma bit_act (d : FlowLocal.Data a U j p) (e : Plane ≃ᵢ Plane) (X : Cloud)
    (x : Plane × Bits) (hk : k ≤ a.topBit j) :
    let l := (run a U).spacing (birth a k)
    siteBit a l k (Selection.pointsOf (act e X)) (e x.1) x.2 =
      siteBit a l k (Selection.pointsOf X) x.1 x.2 := by
  intro l
  have prob := success_image e (Selection.pointsOf X) x.1
    (birth_length d hk).1 d.size.τ.τ.1 d.small a.b k
  simp only [Selection.points_image,siteBit,List.map_map,Function.comp_def]
  simp only [success] at prob
  rw [prob]

lemma bits_match (d : Data a U j p q) (e : Plane ≃ᵢ Plane)
    (hz : z ∈ p.domain) (hw : e z ∈ q.domain) (hp : room p z X) (hq : room q z X)
    (sub : I ⊆ X) :
    let r := run a U
    r.bits j p (down p X) (down p I) =
      r.bits j q (down q (act e X)) (down q (act e I)) := by
  intro r
  have hq' := (Aligned.room_act e).mpr hq
  have left := (placed hz hp).sub sub
  have right := (placed hw hq').sub (act_sub e sub)
  rw [Run.bits,Run.bits,down_rep p I,down_rep q (act e I),
    Finset.prod_image left.injective,Finset.prod_image right.injective]
  conv_rhs => rw [show act e I = I.image (imagePoint e) from rfl,
    Finset.prod_image (imagePoint_injective e).injOn]
  refine Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun k m => ?_
  have hk : k ≤ a.topBit j := Nat.lt_succ_iff.mp (Finset.mem_range.mp m)
  rw [bit_plane d.left hz hp (sub hx) hk,bit_plane d.right hw hq' (act_mem e (sub hx)) hk]
  exact (bit_act d.left e X x hk).symm

lemma retained_act (e : Plane ≃ᵢ Plane) (b : Bool) (a : Params) (j : ℕ)
    (p q : Period) (z : Plane) (C : Cloud) (f : Patch) :
    retained a j q (e z,act e C,twist a j e b f) = act e (retained a j p (z,C,f)) := by
  unfold retained act
  rw [Finset.filter_image]
  apply congrArg (Finset.image _)
  refine Finset.filter_congr fun x _ => ?_
  constructor
  · rintro ⟨v,hv,h,eq⟩
    change twist a j e b f v = e x.1 at eq
    rw [twist,ite_eq_left hv] at eq
    exact ⟨axis b v,(axis_band b).mpr hv,by rwa [axis_rad],e.injective eq⟩
  rintro ⟨v,hv,h,eq⟩
  exact ⟨axis b v,(axis_band b).mpr hv,by rwa [axis_rad],
    (twist_axis e b f hv).trans (congrArg e eq)⟩

lemma roots_match (d : Data a U j p q) (b : Bool)
    (hz : z ∈ p.domain) (hw : e z ∈ q.domain)
    (hp : room p z (C ∪ A)) (hq : room q z (C ∪ A)) (lab : f ∈ labels a j C) :
    let r := run a U
    r.bits j p (down p C ∪ down p A)
      (down p A ∪ r.retained j p (Volume.view a j p z C f)) =
    r.bits j q (down q (act e C) ∪ down q (act e A))
      (down q (act e A) ∪ r.retained j q (Volume.view a j q (e z) (act e C) (twist a j e b f))) := by
  intro r
  have pc := (placed hz hp).sub (C := C) Finset.subset_union_left
  have qc := (placed hw ((Aligned.room_act e).mpr hq)).sub
    (act_sub e (show C ⊆ C ∪ A from Finset.subset_union_left))
  have left : r.retained j p (Volume.view a j p z C f) = down p (retained a j p (z,C,f)) :=
    BitJet.retained_move (U := U) (Aligned.inj pc.2) lab z
  have right : r.retained j q (Volume.view a j q (e z) (act e C) (twist a j e b f)) =
      down q (retained a j q (e z,act e C,twist a j e b f)) :=
    BitJet.retained_move (U := U) (Aligned.inj qc.2) (twist_label e b lab) (e z)
  rw [left,right,retained_act,← down_union,← down_union,← down_union,← down_union,
    ← act_union,← act_union]
  exact bits_match d e hz hw hp hq (BitJet.root_subset ..)

end Orient.Evo.Volume.Rates
