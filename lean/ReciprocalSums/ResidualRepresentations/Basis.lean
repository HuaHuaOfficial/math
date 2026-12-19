import ReciprocalSums.SelmerCompanions.JKernel
import ReciprocalSums.TameSymbols.Cup

/-!
# Geometric two-torsion as a unipotent representation

The quotient and invariant coordinates are read from the two nonzero
geometric roots. The off-diagonal term is the genuine Kummer character
of m, including when that character is trivial.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Selmer (Γ Ω ι sign Quad Cuts sign_inj sign_sq sign_one sign_neg_one)
open ReciprocalSums.SelmerCompanions ReciprocalSums.TameSymbols
open scoped Classical

def parity (u : ℤˣ) : ZMod 2 := if u=1 then 0 else 1

theorem parity_mul (u v : ℤˣ) : parity (u*v)=parity u+parity v := by
  rcases Int.units_eq_one_or u with rfl|rfl <;>
    rcases Int.units_eq_one_or v with rfl|rfl <;> decide

theorem parity_trivial (u : ℤˣ) : parity u=0 ↔ u=1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> decide

variable {K : Type} [Field K] {m D : K}

def fiber (m D : K) : AddSubgroup (Geom m D) where
  carrier := {P | P+P=0}
  zero_mem' := zero_add _
  add_mem' := by
    intro P Q hP hQ
    change (P+Q)+(P+Q)=0
    rw [add_add_add_comm,show P+P=0 from hP,show Q+Q=0 from hQ,zero_add]
  neg_mem' := by
    intro P hP
    change -P + -P=0
    rw [←neg_add_rev,show P+P=0 from hP,neg_zero]

def move (σ : Γ K) : fiber m D →+ fiber m D where
  toFun P := ⟨act m D σ P.val,by
    change act m D σ P.val+act m D σ P.val=0
    rw [←act_add,show P.val+P.val=0 from P.property,act_zero]⟩
  map_zero' := rfl
  map_add' P Q := Subtype.ext (act_add σ P.val Q.val)

def read (r : Ω K) (P : fiber m D) := parity (mark (root (ι K D) r) P.val)

theorem read_move (σ : Γ K) (r : Ω K) (P : fiber m D) :
    read (σ r) (move σ P)=read r P :=
  congrArg parity (mark_map (r:=r) σ.toRingHom (σ.commutes m) (σ.commutes D) P.val)

variable [CharZero K] (hm : m≠0) (hl : m≠1) (hd : D≠0)
    {r : Ω K} (hr : r^2=ι K m)

def readHom : fiber m D →+ ZMod 2 where
  toFun := read r
  map_zero' := by change parity 1=0; decide
  map_add' P Q :=
    (congrArg parity (mark_add (emb_zero hm) (emb_one hl) (emb_zero hd) hr
      P.val Q.val P.property Q.property)).trans (parity_mul _ _)

def frame : fiber m D →+ ZMod 2 × ZMod 2 :=
  let a := readHom hm hl hd hr
  a.prod (a+readHom hm hl hd (neg_root hr))

theorem frame_apply (P : fiber m D) :
    frame hm hl hd hr P=(read r P,read r P+read (-r) P) := rfl

theorem frame_injective : Function.Injective (frame hm hl hd hr) := by
  intro P Q he
  have hh : frame hm hl hd hr (P-Q)=0 := by rw [map_sub,he,sub_self]
  rw [frame_apply] at hh
  have ha : read r (P-Q)=0 := congrArg Prod.fst hh
  have hb : read r (P-Q)+read (-r) (P-Q)=0 := congrArg Prod.snd hh
  rw [ha,zero_add] at hb
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact marks_trivial (emb_zero hm) (emb_one hl) (emb_zero hd) hr (P-Q).val
    (P-Q).property ((parity_trivial _).mp ha) ((parity_trivial _).mp hb)

theorem parity_exists (i : ZMod 2) : ∃ u : ℤˣ, parity u=i := by
  rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) i with rfl|rfl
  · exact ⟨1,by decide⟩
  exact ⟨-1,by decide⟩

theorem frame_surjective : Function.Surjective (frame hm hl hd hr) := by
  rintro ⟨a,b⟩
  obtain ⟨u,hu⟩ := parity_exists a
  obtain ⟨v,hv⟩ := parity_exists (b-a)
  obtain ⟨P,hP,h₁,h₂⟩ := prescribed_marks hm hl hd hr (sign_sq (Ω K) u) (sign_sq (Ω K) v)
  refine ⟨⟨P,hP⟩,?_⟩
  rw [frame_apply]
  simp only [read,←sign_inj (Ω K) h₁,←sign_inj (Ω K) h₂,hu,hv]
  congr 1
  abel

def basis : fiber m D ≃+ ZMod 2 × ZMod 2 :=
  AddEquiv.ofBijective _ ⟨frame_injective hm hl hd hr,frame_surjective hm hl hd hr⟩

theorem frame_move {κ : Quad K} (hκ : Cuts m κ) (σ : Γ K) (P : fiber m D) :
    frame hm hl hd hr (move σ P) =
      ((frame hm hl hd hr P).1+bits κ σ*(frame hm hl hd hr P).2,(frame hm hl hd hr P).2) := by
  have h := hκ.action hr σ
  have h₁ := read_move σ r P
  have h₂ := read_move σ (-r) P
  rw [map_neg] at h₂
  rw [frame_apply,frame_apply]
  rcases Int.units_eq_one_or (κ σ) with he|he
  · rw [he,sign_one,one_mul] at h
    rw [h] at h₁ h₂
    simp only [h₁,h₂,bits,he,↓reduceIte,zero_mul,add_zero]
  rw [he,sign_neg_one,neg_one_mul] at h
  rw [h] at h₁
  rw [h,neg_neg] at h₂
  rw [h₂,h₁,bits,he,ite_eq_right (by decide : (-1:ℤˣ)≠1),one_mul]
  exact (by decide : ∀ a b : ZMod 2, (b,b+a)=(a+(a+b),a+b)) _ _

end ReciprocalSums.ResidualRepresentations
