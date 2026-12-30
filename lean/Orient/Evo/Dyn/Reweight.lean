import Orient.Evo.Dyn.Colours
import Orient.Evo.Flux

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j n k K : ℕ} {x : Fin n → Plane}

lemma marked_points (x : Fin n → Plane) (w : Fin n → Word k) :
    points (marks x w) = LJ.Exp.cf x := by
  apply Subtype.ext
  ext z
  simp [points,marks,LJ.Exp.cf]

lemma marked_sector (m : ∀ i, x i ∈ p.domain) (w : Fin n → Word (r.a.topBit j+1))
    (h : separated p r.a.η (marks x w)) : r.sectorOK j p (marks x w) := by
  refine ⟨h,fun y hy => ?_⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨m i,fun l hl => Nat.le_of_lt_succ (mem_bits.mp hl).choose⟩

lemma marked_sep (hx : Function.Injective x) (w : Fin n → Word k) (v : Fin n → Word K)
    (h : separated p r.a.η (marks x w)) : separated p r.a.η (marks x v) := by
  intro y hy z hz ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
  exact h (tagged x w i) (Finset.mem_image_of_mem (tagged x w) (Finset.mem_univ i)) (tagged x w a)
    (Finset.mem_image_of_mem (tagged x w) (Finset.mem_univ a))
    fun e => ne (by rw [tagged_inj hx w e])

lemma marked_hard (p : Period) (η : ℝ) (hx : Function.Injective x)
    (w : Fin n → Word k) (v : Fin n → Word K) :
    hardFactor η p (marks x w) = hardFactor η p (marks x v) := by
  have e {l : ℕ} (u : Fin n → Word l) :
      hardFactor η p (marks x u) =
        Real.sqrt (∏ i, ∏ a ∈ Finset.univ.erase i, step01 ((sepDist p (x i) (x a)-η)/η)) := by
    rw [hardFactor,show marks x u = Finset.univ.image (tagged x u) from rfl,
      Finset.prod_image (tagged_inj hx u).injOn]
    apply congrArg Real.sqrt
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.image_erase (tagged_inj hx u),Finset.prod_image (tagged_inj hx u).injOn]
    rfl
  rw [e,e]

lemma bit_prefix (h : k+1 ≤ K) (w : Fin n → Word (k+1)) (v : Fin n → Block (k+1) K → Bool) :
    keepBits k (marks x (words n h (w,v))) = marks x w := by
  rw [keepBits,marks,Finset.image_image]
  apply Finset.image_congr
  intro i _
  refine Prod.ext rfl ?_
  change (bits (join h (w i) (v i))).filter (· ≤ k) = bits (w i)
  ext l
  rw [Finset.mem_filter,mem_bits,mem_bits]
  constructor
  · rintro ⟨⟨d,hl⟩,t⟩
    exact ⟨Nat.lt_succ_of_le t,by simpa [join,Nat.lt_succ_of_le t] using hl⟩
  rintro ⟨t,hl⟩
  exact ⟨⟨t.trans_le h,by simpa [join,t]⟩,Nat.le_of_lt_succ t⟩

def freshWeight (r : Run) (j : ℕ) (p : Period) (Y : Cloud) :=
  ∏ z ∈ Y, ∏ i ∈ fresh r j, r.bit p Y z i

lemma fresh_nonneg (g : Gates r j) (hp : r.a.minL j ≤ p.L) {Y : Cloud}
    (ok : r.sectorOK j p Y) : 0 ≤ freshWeight r j p Y :=
  Finset.prod_nonneg fun _ hz => Finset.prod_nonneg fun _ hi =>
    (bit_unit g hp ok hz (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)).1

lemma prefix_prod (hx : Function.Injective x)
    (g : Gates r (j+1)) (hp : r.a.minL (j+1) ≤ p.L)
    (h : r.a.topBit j+1 ≤ r.a.topBit (j+1)+1)
    (w : Fin n → Word (r.a.topBit j+1))
    (v : Fin n → Block (r.a.topBit j+1) (r.a.topBit (j+1)+1) → Bool)
    (ok : r.sectorOK (j+1) p (marks x w))
    (ok' : r.sectorOK (j+1) p (marks x (words n h (w,v)))) :
    let X := marks x w
    let Y := marks x (words n h (w,v))
    r.bits (j+1) p Y Y = r.bits j p X X * freshWeight r (j+1) p Y := by
  intro X Y
  have eq : (points X).val = (points Y).val := by simp only [X,Y,marked_points]
  let u := words n h (w,v)
  have b (i) (l) (hl : l ∈ Finset.range (r.a.topBit j+1)) :
      r.bit p Y (tagged x u i) l = r.bit p X (tagged x w i) l := by
    have z := Nat.le_of_lt_succ ((Finset.mem_range.mp hl).trans_le h)
    have m : tagged x w i ∈ X := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨a,d⟩ := (g p hp X ok).2.1 _ ok' eq _ m l z
    have t : l ∈ bits (u i) ↔ l ∈ bits (w i) := by
      have l₀ := Finset.mem_range.mp hl
      change l ∈ bits (join h (w i) (v i)) ↔ _
      simp [mem_bits,l₀,l₀.trans_le h,join]
    change r.gate p X (x i) l = r.gate p Y (x i) l at a
    change r.survival p X (x i) l = r.survival p Y (x i) l at d
    simp only [Run.bit,tagged,t,a,d]
  have e : fresh r (j+1) = Finset.Ico (r.a.topBit j+1) (r.a.topBit (j+1)+1) := by simp [fresh]
  rw [Run.bits,Run.bits,freshWeight,e]
  rw [show Y = Finset.univ.image (tagged x u) from rfl,
      show X = Finset.univ.image (tagged x w) from rfl,Finset.prod_image (tagged_inj hx u).injOn,
      Finset.prod_image (tagged_inj hx w).injOn,Finset.prod_image (tagged_inj hx u).injOn,
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_range_mul_prod_Ico _ h]
  exact congrArg (· * _) (Finset.prod_congr rfl (b i))

end Orient.Evo.Dyn
