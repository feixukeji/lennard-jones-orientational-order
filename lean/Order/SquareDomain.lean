import Order.FacePaths
import Orient.Swap.Str.Rectangle
import Orient.Evo.Winding

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Rec
open Concrete

def gridBox (v : Lattice) (n : ℕ) :=
  Icc (v.1-n) (v.1+n) ×ˢ Icc (v.2-n) (v.2+n)

lemma grid_mem {v x : Lattice} {n : ℕ} : x ∈ gridBox v n ↔ rad (x-v) ≤ n := by
  simp only [gridBox,mem_product,mem_Icc,rad,Prod.fst_sub,Prod.snd_sub]
  omega

lemma grid_card (v : Lattice) (n : ℕ) : (gridBox v n).card = (2*n+1)^2 := by
  rw [gridBox,card_product,Int.card_Icc,Int.card_Icc,pow_two]
  congr 1 <;> omega

lemma grid_image (v : Lattice) (n : ℕ) :
    (Concrete.box n).image (v+·) = gridBox v n := by
  ext x
  rw [mem_image,grid_mem]
  constructor
  · rintro ⟨w,m,rfl⟩
    rw [add_sub_cancel_left]
    exact Evo.mem_box.mp m
  exact fun h => ⟨x-v,Evo.mem_box.mpr h,add_sub_cancel ..⟩

lemma grid_subset_grid {v w : Lattice} {m n : ℕ} (d : rad (w-v)+m ≤ n) :
    gridBox w m ⊆ gridBox v n := by
  intro x hx
  simp only [grid_mem,rad,Prod.fst_sub,Prod.snd_sub] at d hx ⊢
  omega

def gridEnergy (P : Patch) (v : Lattice) (n : ℕ) :=
  Vib.Mod.localEdges n (fun x => P (v+x))

lemma grid_sum (P : Patch) (v : Lattice) (n : ℕ) :
    gridEnergy P v n =
      ∑ x ∈ gridBox v n, (‖P (x+(1,0))-P x‖^2+‖P (x+(0,1))-P x‖^2) := by
  rw [← grid_image,sum_image (add_right_injective v).injOn]
  simp only [gridEnergy,Vib.Mod.localEdges,Vib.edge,Vib.Mod.dx,Vib.Mod.dy,add_assoc]

lemma grid_mono {v w : Lattice} {m n : ℕ} (P : Patch) (d : rad (w-v)+m ≤ n) :
    gridEnergy P w m ≤ gridEnergy P v n := by
  rw [grid_sum,grid_sum]
  exact sum_le_sum_of_subset_of_nonneg (grid_subset_grid d) fun _ _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)

end Orient.Rec
