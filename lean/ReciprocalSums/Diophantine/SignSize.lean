import ReciprocalSums.Diophantine.ThinDivision

/-! Finite and singular coordinates by signed cardinalities.
We do not assume the Eichler–Shimura endomorphism identity.
F maps the residue-point group to itself. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open AddSubgroup
open scoped Classical
variable {G : Type*} [AddCommGroup G]

def fixed (F : G →+ G) : AddSubgroup G := (F-AddMonoidHom.id G).ker

theorem in_fixed {F : G →+ G} {x : G} : x ∈ fixed F ↔ F x=x := by
  change F x-x=0 ↔ _
  exact sub_eq_zero

def delta (F : G →+ G) (x : G) : G := F (F x)-x

def scaled (F : G →+ G) (r s : ℤ) (x : G) : G := s • x-r • F x

def IdentityAt (F : G →+ G) (a : ℕ) : Prop :=
  ∀ X, (2^a:ℕ) • X=0 → F (F X)=X

theorem neg_delta (F : G →+ G) (x : G) : delta (-F) x=delta F x := by
  simp [delta]

theorem neg_identity {F : G →+ G} {a : ℕ} (h : IdentityAt F a) :
    IdentityAt (-F) a := by
  intro X hX
  simp only [AddMonoidHom.neg_apply,map_neg,neg_neg,h X hX]

structure SignSize (F : G →+ G) (a : ℕ) (u : ℤ) : Prop where
  finite : Finite (fixed F)
  thin : Thin (fixed F)
  size : (Nat.card (fixed F):ℤ)=2^a*u

variable {F : G →+ G} {a : ℕ} {r s u : ℤ} {X Q : G}

theorem SignSize.tame (h : SignSize F a u)
    (hQ : (2^a:ℕ) • Q=X) (hδ : delta F Q=0) :
    u • (X+F X)=0 := by
  let _ := h.finite
  have hq : Q+F Q ∈ fixed F := by
    rw [in_fixed,map_add,show F (F Q)=Q from sub_eq_zero.mp hδ,add_comm]
  let Z : fixed F := ⟨_,hq⟩
  have hk := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard Z)
  have hz : Nat.card (fixed F) • (Q+F Q)=0 := congrArg Subtype.val hk
  rw [←Nat.cast_smul_eq_nsmul ℤ,h.size,mul_comm,mul_smul,
    show (2:ℤ)^a=↑((2:ℕ)^a) by simp,Nat.cast_smul_eq_nsmul ℤ,smul_add,←map_nsmul,hQ] at hz
  exact hz

theorem SignSize.divide (h : SignSize F a u) (hX : F (F X)=X)
    (hQ : (2^a:ℕ) • Q=X) (hI : IdentityAt F a) (h₀ : u • (X+F X)=0) :
    (4:ℕ) • (delta F Q+F (delta F Q))=0 := by
  let _ := h.finite
  have hu : 0≤u := by
    by_contra! hu
    have hneg := mul_neg_of_pos_of_neg (by positivity : (0:ℤ)<2^a) hu
    rw [←h.size] at hneg
    omega
  have hcard : Nat.card (fixed F)=2^a*u.toNat := by
    have ht := h.size
    rw [←Int.toNat_of_nonneg hu] at ht
    exact_mod_cast ht
  have hx : X+F X ∈ fixed F := by rw [in_fixed,map_add,hX,add_comm]
  let x : fixed F := ⟨_,hx⟩
  have hc : u.toNat • x=0 := by
    apply Subtype.ext
    change u.toNat • (X+F X)=0
    rw [←Nat.cast_smul_eq_nsmul ℤ,Int.toNat_of_nonneg hu,h₀]
  obtain ⟨Y,hY⟩ := h.thin.divide hcard hc
  have he : (2^a:ℕ) • Y.val=(4:ℕ) • (X+F X) := congrArg Subtype.val hY
  have hf := in_fixed.mp Y.property
  have ht : (2^a:ℕ) • ((4:ℕ) • (Q+F Q)-Y.val)=0 := by
    rw [smul_sub,he,smul_comm,smul_add (2^a:ℕ),←map_nsmul,hQ,sub_self]
  have hh := hI _ ht
  rw [map_sub,map_nsmul,map_add,hf,map_sub,map_nsmul,map_add,hf,
    sub_left_inj] at hh
  unfold delta
  rw [map_sub,show F (F Q)-Q+(F (F (F Q))-F Q)=
    F (F Q)+F (F (F Q))-(Q+F Q) by abel,smul_sub,hh,sub_self]

end ReciprocalSums.EllipticCurves.Inert
