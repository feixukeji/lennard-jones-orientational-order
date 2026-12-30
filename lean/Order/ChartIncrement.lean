import Order.PairVariation
import Order.ListVariation
import Order.GroupTests

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q r T H : ℝ}
    (G : Net b p y l q) {s : G.Sites} {M L : ℕ} {D : Finset Lattice}
    {ζ : Lattice → ℝ} {a : Params} {U : Correction}

def shortPart (a : Params) (U : Correction) (T r : ℝ) (J : Finset ℕ) (z : InputVec b) :=
  G.shortPairs a T r z + ∑ k ∈ J, G.groupAt a U k z

lemma chart_increment (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (deep : 150*M ≤ G.distance s)
    (openP : G.openAt s M) (size : narrow D M) (hr : 8*listRadius a*r ≤ M)
    (safe : Block.Protected D (4*listRadius a*r) ζ) (p₀ : Block.Frame D L)
    (mar : Margin a l) (reg : Regular a.η H U) (hb : 1 ≤ listRadius a) (pr : 1 ≤ r)
    (J : Finset ℕ) (short : ∀ k ∈ J, (2:ℝ)^k < r)
    (u w : InputVec b) (Y Z : Field L)
    (supp : G.supported s D ζ ((flatten b).symm w)) (tz : p₀.Supported ζ Z)
    (align : ∀ v ∈ D, G.readPatch s ((flatten b).symm u) v = Y (p₀.atSite v))
    (align' : ∀ v ∈ D, G.readPatch s ((flatten b).symm (u+w)) v = (Y+Z) (p₀.atSite v)) :
    G.shortPart a U T r J (u+w) - G.shortPart a U T r J u =
      Mod.nearEnergy a U l r J (Y+Z) - Mod.nearEnergy a U l r J Y := by
  have bp := zero_le_one.trans hb
  have rp := zero_le_one.trans pr
  have br : r ≤ listRadius a*r := le_mul_of_one_le_left rp hb
  have room : 2*(4*listRadius a*r) ≤ M := by linarith only [hr]
  have small : r ≤ M := by linarith only [rp,br,hr]
  have reach (v : Lattice) (hv : ‖pt v‖ ≤ listRadius a*r) :
      (hex v:ℝ) ≤ 4*listRadius a*r := by
    linarith only [route_length v,hv,norm_nonneg (pt v)]
  have pairs := G.pair_variation (T := T) hl pin fixed deep openP.1 size room safe p₀ a small
    (fun v hv => reach v (((offsets_iff _ _).mp hv).2.trans br)) u w Y Z supp tz align align'
  unfold shortPart Mod.nearEnergy Mod.partialLists
  rw [add_sub_add_comm,add_sub_add_comm,pairs,add_right_inj,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have fit : 8*listRadius a*2^k ≤ M :=
    (mul_le_mul_of_nonneg_left (short k hk).le (by positivity : 0 ≤ 8*listRadius a)).trans hr
  refine G.list_variation hl pin deep openP size room safe p₀ mar reg k fit ?_
    u w Y Z supp tz align align'
  intro v hv
  rcases mem_insert.mp hv with rfl|mem
  · rw [show hex (0:Lattice) = 0 from rfl,Nat.cast_zero]
    positivity
  exact reach v (((offsets_iff _ _).mp mem).2.trans (mul_le_mul_of_nonneg_left (short k hk).le bp))

lemma shifted_drive (p₀ : Block.Frame D L) (mar : Margin a l) (reg : Regular a.η H U)
    (hb : 1 ≤ listRadius a) (pr : 1 ≤ r) (J : Finset ℕ) (short : ∀ k ∈ J, (2:ℝ)^k < r)
    (safe : Block.Protected D (4*listRadius a*r) ζ)
    {Y X Z : Field L} (tz : p₀.Supported ζ Z) (w : Plane)
    (align : ∀ v ∈ D, X (p₀.atSite v) = Y (p₀.atSite v) + w) :
    fderiv ℝ (Mod.nearEnergy a U l r J) X Z =
      fderiv ℝ (Mod.nearEnergy a U l r J) Y Z := by
  let W : Field L := fun _ => w
  have common : fderiv ℝ (Mod.nearEnergy a U l r J) X Z =
      fderiv ℝ (Mod.nearEnergy a U l r J) (Y+W) Z :=
    Block.common_smooth p₀ p₀ mar reg hb pr short safe tz tz align (fun _ _ => rfl)
  rw [common]
  have rel (V : Field L) (i : Vib.Sites L) : relative i (V+W) = relative i V := by
    funext v
    simp only [relative,FinVol.reindex p₀.pos,Pi.add_apply,W,add_sub_add_right_eq_sub]
  have invariant (V : Field L) :
      Mod.nearEnergy a U l r J (V+W) = Mod.nearEnergy a U l r J V := by
    simp only [Mod.nearEnergy,Mod.pairs,Mod.partialLists,Mod.item,rel]
  have path (t : ℝ) :
      Mod.nearEnergy a U l r J (Y+W+t • Z) = Mod.nearEnergy a U l r J (Y+t • Z) := by
    rw [add_right_comm Y,invariant]
  have sm := Mod.near_smooth (M := L) (r := r) (S := J) mar reg
  exact (Mod.Line.along (sm.contDiffAt (x := Y+W)) Z).first.unique
    ((Mod.Line.along (sm.contDiffAt (x := Y)) Z).first.congr_of_eventuallyEq (.of_forall path))

end Orient.Vib.Pinned.Net
