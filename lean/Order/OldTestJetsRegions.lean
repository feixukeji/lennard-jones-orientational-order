import Order.OldTestJetsFit
import Order.StripMembers
import Orient.Swap.Loc.Contrast

noncomputable section
open LJ LJ.Local Set Filter Real Topology Finset
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete

variable {a : Params} {j k : ℕ} {l : ℝ}

private lemma flat_count {α β : Type} {L : List α} {f : α → List β} {p q : ℕ}
    (len : L.length ≤ p) (each : ∀ x, (f x).length ≤ q) :
    (L.flatMap f).length ≤ p*q := by
  refine le_trans ?_ (Nat.mul_le_mul_right q len)
  clear len
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (each x)

-- Count the list itself, including repeated rectangles.
lemma rectangle_count {R : ℕ} (a : Params) (hr : 1000 ≤ R) (hk : 1 ≤ k) :
    (rectangles a R k).length ≤ R^4 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have cut (lo hi : ℤ) (span : (hi-lo).toNat ≤ 10*R) :
      (pieces (mesh a R (n+1)) lo hi).length ≤ 10*R := by
    rw [pieces,List.length_map]
    simpa using max_le (by omega : 1 ≤ 10*R)
      ((Nat.div_le_self (hi-lo).toNat (mesh a R (n+1))).trans span)
  have count : (rectangles a R (n+1)).length ≤ 2*(2*(10*R*(10*R*(2*2)))) := by
    unfold rectangles
    dsimp only
    refine flat_count (le_refl 2) fun side => flat_count (le_refl 2) fun short => ?_
    let d := strip R (n+1) side
    let r := if short then (d.1:ℤ) else (d.2:ℤ)
    have lim : d.1 ≤ 5*R ∧ d.2 ≤ 5*R := by
      obtain ⟨_,inner,_,outer,_⟩ := Str.bounds R n
      have le : d.1 ≤ d.2 := Nat.le_add_right _ _
      cases side <;> unfold d at * <;> omega
    have row : (r-(1-r)).toNat ≤ 10*R := by unfold r; split <;> omega
    have col : ((d.2:ℤ)-d.1).toNat ≤ 10*R := by omega
    refine flat_count (cut _ _ row) fun _ => flat_count (cut _ _ col) fun _ => ?_
    exact flat_count (le_refl 2) fun _ => le_rfl
  refine count.trans ?_
  have le : 1600 ≤ R^2 := (by norm_num : 1600 ≤ (1000:ℕ)^2).trans (Nat.pow_le_pow_left hr _)
  exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right (R^2) le).trans_eq (by ring))

lemma region_counts {R : ℕ} (hr : 1000 ≤ R) :
    (extend (patch R true)).card ≤ R^4 ∧ (patch R true).card ≤ R^4 ∧
    (faces (patch R true)).card ≤ R^4 := by
  let V := patch R true
  have b : V.card ≤ R^3 := by
    refine (card_filter_le _ _).trans ?_
    rw [Concrete.box,card_product,Int.card_Icc]
    calc
      _ ≤ 15*R*(15*R) := Nat.mul_le_mul (by omega) (by omega)
      _ = R^2*225 := by ring
      _ ≤ R^3 := by rw [pow_succ _ 2]; gcongr; omega
  have count : (V ×ˢ (univ : Finset (Fin 6))).card ≤ R^3*6 := by
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ b
  have le : R^3 + R^3*6 ≤ R^4 := by
    rw [pow_succ R 3]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (R^3) (by omega : 7 ≤ R))
  exact ⟨(Finset.card_union_le ..).trans ((Nat.add_le_add b (Finset.card_image_le.trans count)).trans le),
    b.trans (by omega),(card_filter_le ..).trans (count.trans (by omega))⟩

lemma lengths_eq {p : Period} {M : Cloud} {F : Patch} {z : Plane}
    {v : Lattice} (s : Scale a j l) (lo : 2*a.R j ≤ rad v) (hi : 4*rad v ≤ 23*a.R j)
    (hk : k ≤ a.topBit j) (u : Map) :
    lengths (shiftedPatch p M (extend (patch (a.R j) true)) F u) v k =
      lengths (relativeField a j p M z F u) v k := by
  let P := fun w => relativeField a j p M z F u (v+w)
  let T : Patch := fun _ => z
  unfold lengths
  refine List.map_congr_left fun t ht => congrArg frob ?_
  refine (test_local (G := (1:ℝ) • P + T) ?_ ht).trans ?_
  · intro w hw
    have b : 32*2^k ≤ a.R j :=
      (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans s.active
    have rw' : rad w ≤ 4*2^k := (le_max_left _ _).trans hw
    have m : v+w ∈ extend (patch (a.R j) true) := by
      apply in_extended
      apply in_patch <;> simp only [rad,Prod.fst_add,Prod.snd_add] at lo hi rw' ⊢ <;> omega
    simp only [shiftedPatch,one_smul,Pi.add_apply,P,T,relativeField,ite_eq_left m,sub_add_cancel]
  rw [test_linear ht,test_constant ht (by positivity) (show ConstantDiff T by intro i k; rfl),
    one_smul,add_zero]

lemma Scale.factor (s : Scale a j l) {m : ℝ} (hm : 1 ≤ m) (le : m ≤ a.R j) :
    WidthOK (a.R j) (a.C₁*a.lam*m^(1/8:ℝ)) := by
  have one := Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 1/8)
  have up := (Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1:ℝ)/8 ≤ 1)).trans_eq
    (Real.rpow_one _)
  exact WidthOK.simple (by linarith only [s.hr])
    ⟨s.amp.1.trans (le_mul_of_one_le_right (inv_nonneg.mpr (Nat.cast_nonneg _) |>.trans s.amp.1) one),
     (mul_le_of_le_one_left (zero_le_one.trans one) s.amp.2).trans (up.trans le)⟩

lemma Scale.rect (s : Scale a j l) (hk : k ∈ Finset.Icc 1 (last a j)) :
    WidthOK (a.R j) (a.C₁*a.lam*((a.R j:ℝ)/mesh a (a.R j) k)^(1/8:ℝ)) := by
  have p := s.mesh_pos k hk
  exact s.factor ((one_le_div (by positivity)).mpr
    (Nat.cast_le.mpr ((Str.mesh_le ..).trans (Nat.div_le_self _ _))))
      (div_le_self (by positivity) (by exact_mod_cast p))

end Orient.Swap.Jet.OldTest
