import ReceiverPrimitiveMoment
import ReceiverCMTower

/-! CM-weighted interpolation. Horizontal coordinates are taken from
the actual ideal representatives; the vertical digit is intrinsic to
the marked pair. No bijection between Galois and ideal actions is used. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {A : Type} [CommRing A] [IsDedekindDomain A]
variable {n p N q : ℕ} {K : Type*} [Field K]
variable {f : Form p N} {o : Oriented A f} {e : A →+* ℤ_[2]}
variable (D : Fibre e o n) (π : A →+* ZMod N) (B : Reps A N q)

def coord (a : ClassGroup A → ℤ_[2]) (d : Disk A n) : ZMod (2^n) :=
  red n (a d.1) - Dyadic.digit n d.2

variable [Fintype (ClassGroup A)]

def Labels (a : ClassGroup A → ℤ_[2]) : Prop :=
  ∀ c, Parameter e o (B.rep c).val (a c)

theorem labels (even : 2∣N) (ho : Odd (Fintype.card (ClassGroup A))) :
    ∃ a, Labels (e:=e) (o:=o) B a := by
  have hh := fun c => (B.hN c).smaller even
  exact Classical.axiomOfChoice fun c =>
    Parameter.exists (o:=o) ho (Away.of_clean (hh c) e) (Away.of_clean (hh c) _)

theorem intrinsic {a : ClassGroup A → ℤ_[2]} (ha : Labels (e:=e) (o:=o) B a)
    (even : 2∣N) (d : Disk A n) :
    D.Labeled π (D.genuine π B d) (coord a d) :=
  ⟨_,d.2,_,(B.hN d.1).smaller even,ha d.1,rfl,rfl⟩

theorem translated {a : ClassGroup A → ℤ_[2]} (ha : Labels (e:=e) (o:=o) B a)
    (even : 2∣N) (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
    {J : Ideal A} {b : ℤ_[2]} {σ : Disk A n ≃ Disk A n}
    (hσ : D.Translates π B J b σ) (d : Disk A n) :
    coord a (σ d) = coord a d + red n b :=
  D.unique π hu (intrinsic D π B ha even (σ d))
    ((hσ d).2 _ (intrinsic D π B ha even d))

variable (θ : AddChar (ZMod (2^n)) K) (ψ : AddChar (R n) K)
variable (a : ClassGroup A → ℤ_[2])

def trSum (G : Disk A n → K) : K :=
  ∑ d, θ (coord a d) * G d

def orbital [CharZero K] (G : Disk A n → K) : K :=
  ∑ c, θ (red n (a c)) * moment θ ψ (fun u => G (c,u))

def raised (G : PairClass → K) (L : ClassGroup A → AddSubgroup A → AddSubgroup A → K)
    (d : Disk A n) : K :=
  modified o e (B.rep d.1).val (fun u => G (D.genuine π B (d.1,u))) (L d.1) d.2

theorem global_fourier [CharZero K] (hn : 0<n) (ht : θ.IsPrimitive)
    (hz : ψ.IsPrimitive) (G : Disk A n → K) :
    kernel θ ψ 1 * orbital θ ψ a G = trSum θ a G := by
  unfold trSum orbital Disk
  rw [Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [mul_left_comm,fourier θ ψ hn ht hz,sum,Finset.mul_sum]
  simp only [coord,sub_eq_add_neg,AddChar.map_add_eq_mul,char,mul_assoc]

theorem lower_terms [CharZero K] (hn : 0<n) (ht : θ.IsPrimitive)
    (G : PairClass → K) (L : ClassGroup A → AddSubgroup A → AddSubgroup A → K) :
    trSum θ a (raised D π B G L) = trSum θ a (G ∘ D.genuine π B) := by
  unfold trSum Disk
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [coord,sub_eq_add_neg,AddChar.map_add_eq_mul,mul_assoc,← Finset.mul_sum]
  exact congrArg (θ (red n (a c)) * ·) (deplete θ o e (B.rep c).val hn ht
    (fun u => G (D.genuine π B (c,u))) (L c))

theorem weighted [CharZero K] (hn : 0<n) (ht : θ.IsPrimitive) (hz : ψ.IsPrimitive)
    (G : PairClass → K) (L : ClassGroup A → AddSubgroup A → AddSubgroup A → K) :
    kernel θ ψ 1 * orbital θ ψ a (raised D π B G L) =
      trSum θ a (G ∘ D.genuine π B) := by
  rw [global_fourier θ ψ a hn ht hz,lower_terms D π B θ a hn ht]

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.translated
#print axioms DotsCurve.Center.Receiver.CM.Tate.weighted