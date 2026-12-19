import ReciprocalSums.TraceDivisibility.Integral

/-! The actual isomorphism is induced by field extension. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

abbrev mult (G : Type*) [AddCommGroup G] (n : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom ((2:ℕ)^n) : G →+ G).range

abbrev MQ (G : Type*) [AddCommGroup G] (n : ℕ) := G ⧸ mult G n

lemma mq_eq {G : Type*} [AddCommGroup G] (n : ℕ) (x y : G) :
    (x : MQ G n)=(y : MQ G n) ↔ ∃ v : G, y=x+(2:ℕ)^n • v := by
  rw [QuotientAddGroup.eq]
  change (∃ v : G, (2:ℕ)^n • v= -x+y) ↔ _
  exact exists_congr fun _ => by rw [eq_neg_add_iff_add_eq,eq_comm]

def includeMod (χ : Quad ℚ) (m : ℚ) (n : ℕ) :
    MQ (Points m) n →+ MQ (Points (fieldParam χ m)) n :=
  QuotientAddGroup.map _ _ (extend χ m) (by
    rintro x ⟨v,rfl⟩
    exact ⟨extend χ m v,(map_nsmul (extend χ m) _ _).symm⟩)

lemma bijective (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (n : ℕ) : Function.Bijective (includeMod χ m n) := by
  constructor
  · intro a b h₀
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective b
    exact (mq_eq n u v).mpr ((dyadic_reflect s h hd n v u).mp
      ((mq_eq n (extend χ m u) (extend χ m v)).mp h₀))
  intro a
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨v,hv⟩ := dyadic_onto s h hd n u
  exact ⟨(v : MQ (Points m) n),(mq_eq n (extend χ m v) u).mpr hv⟩

def actualIso (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (n : ℕ) :
    MQ (Points m) n ≃+ MQ (Points (fieldParam χ m)) n :=
  AddEquiv.ofBijective (includeMod χ m n) (bijective s h hd n)

lemma actualIso_mk (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (n : ℕ) (P : Points m) :
    actualIso s h hd n (P : MQ (Points m) n) =
      (extend χ m P : MQ (Points (fieldParam χ m)) n) := rfl

end ReciprocalSums.TraceDivisibility
