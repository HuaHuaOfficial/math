import ReciprocalSums.TameSymbols.Action
import ReciprocalSums.TameSymbols.CycloLocal
import ReciprocalSums.TameSymbols.Transverse

/-!
# The first two local digits of the actual cyclotomic action
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer PowerSeries
open scoped Classical
variable {K : Type} [Field K] {r : ℕ} [hr : Fact r.Prime]
    {ζ : Ω K} {g : (ZMod r)ˣ} {e : (ZMod r)ˣ → ℕ}

theorem log_two_power (hr8 : r%8=1) (hg : orderOf g=r-1) (he : ∀ u, g^(e u)=u)
    (hq : quadraticChar (ZMod r) g= -1)
    (ha : ∃ a : ZMod r, a^2=2 ∧ ¬IsSquare a)
    {x : (ZMod r)ˣ} {i : ℕ} (hx : (x:ZMod r)=2^i) :
    coeff 1 (twist (e x))=0 ∧ coeff 2 (twist (e x))=(i:ZMod 2) := by
  obtain ⟨a,ha,hn⟩ := ha
  have h0 : a≠0 := by intro h;rw [h] at hn;exact hn IsSquare.zero
  let b := Units.mk0 a h0
  have hodd := log_odd he hq (a:=b) hn
  have hb : (e b:ZMod 2)=1 := by
    obtain ⟨k,hk⟩ := hodd
    rw [hk,two_mul,Nat.cast_add,Nat.cast_add,ReciprocalSums.HilbertSymbols.twice,Nat.cast_one,zero_add]
  have hx' : g^(2*(e b*i))=x := by
    rw [mul_left_comm, pow_mul,he,pow_mul]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    change (a^2)^i=(x:ZMod r)
    rw [ha,hx]
  have hm := log_eight hr8 hg he hx'
  rw [twist_congr (by decide : 1<8) hm,twist_congr (by decide : 2<8) hm,
    (twist_even _).1,(twist_even _).2,Nat.cast_mul,hb,one_mul]
  exact ⟨rfl,rfl⟩

theorem act_dyadic (hr8 : r%8=1) (hζ : IsPrimitiveRoot ζ r)
    (hg : orderOf g=r-1) (he : ∀ u, g^(e u)=u)
    (hq : quadraticChar (ZMod r) g= -1)
    (ha : ∃ a : ZMod r, a^2=2 ∧ ¬IsSquare a) (F : K →+* ℚ_[2]) :
    DyadicAction (tameAction hζ e) F := by
  have h (σ : Γ ℚ_[2]) : coeff 1 (tameAction hζ e (resGal F σ))=0 ∧
      coeff 2 (tameAction hζ e (resGal F σ))=bits urFive σ := by
    obtain ⟨i,hi,hb⟩ := local_exponent (hr.out.odd_of_ne_two (by omega)) hζ F σ
    rw [hb]
    exact log_two_power hr8 hg he hq ha hi
  exact ⟨fun σ => (h σ).1,fun σ => (h σ).2⟩

end ReciprocalSums.TameSymbols
