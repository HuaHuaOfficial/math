import ReciprocalSums.DescentCohomology.CTDecode
import ReciprocalSums.DescentCohomology.CTQuote

/-! # Compatible local ramified rows
Use the very same integral table both for the scalar specialization
and the inverse transform.  Pushforward is literal and has no loss
involving the variable unramified order. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer CM.AxisPair ReciprocalSums.Frobenius Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h:ℕ} {Z:Points (m:C)→+C}
    {ζ:A} {u:ZMod (2^n)→CM.Tate.U n} {g:ZMod (2^n)→G}
    {B:Type} [AddCommGroup B] [Fintype B] {V:B→Geom (m:k)}
    {d:B} {f:G} {x:L}

def Rebuilt (m:ℚ) (Z:Points (m:C)→+C) (V:B→Geom (m:k))
    (g:ZMod (2^n)→G) (ζ:A) (q:ZMod (2^n)→+B)
    (f:G) (x:L) (h:ℕ) (d:B) (p:B→O) : Prop :=
  ∀i,rebuilt g ζ q f x h d p i=Z (local_view m (V i))

theorem measured_shell (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hZ:NormalLog (m:=m) Z) (H:HalfLine m ζ V) (hf:cyclo 2 f) (hfix:f ζ=ζ)
    (hd:(2:ℕ)^h•d=0) (hs:∀i,act (m:k) f (V i)=V (i+d)) (hx:Normal f (2^h) x)
    (q:ZMod (2^n)→+B) (ht:∀t,∀i,act (m:k) (g t) (V i)=V (i+q t)) :
    ∃p:B→O, Rebuilt m Z ((2:ℕ)^n • V) g ζ q f x h d p ∧
      ∀(η:AddChar B C) (ξ:AddChar (ZMod (2^n)) C), (∀t,ξ t=η (-q t)) →
      ‖phase f x (2^h) (η d)‖=1 ∧
      (2:C)^n*weighted η id (Z ∘ local_view m ∘ V) =
        CM.Tate.kernel ξ (High.branch hζ) 1 * (phase f x (2^h) (η d) *
          weighted η id (pulse (fun i=>(p i:k)))) := by
  obtain ⟨c,hc⟩:=ramified_weave s hζ hZ H hf hfix hd hs hx
  refine ⟨folded q c,?_,?_⟩
  · intro i
    rw [fixed_cost s hζ hc q ht, Pi.smul_apply, map_nsmul, map_nsmul, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  intro η ξ he
  refine ⟨phase_unit h hx ?_ (char_finite η d).2,?_⟩
  · rw [←AddChar.map_nsmul_eq_pow,hd,AddChar.map_zero_eq_one]
  rw [←literal_weight q ht η ξ he,paired_weight hζ hc η ξ,fold_weight q c η ξ he]

variable {D:Type} [AddCommGroup D] {b:ℕ}

theorem sum_lift (π:B→+D) (i:D) (a:B) (y:B→L) :
    (∑j,if π j=i then toC (y (j-a)) else 0)=
      toC (Integral.pile π y (i-π a)) := by
  rw [Integral.pile,map_sum]
  conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight a)]
  refine sum_congr rfl fun j _=>?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,map_add,eq_sub_iff_add_eq,
    apply_ite toC,map_zero]

theorem shifted_row (π:B→+D) (i:D) (q:ZMod (2^n)→+B)
    {v:ℕ→L} (hv:Compatible f v) (hh:b≤h) (hd:(2:ℕ)^b•(π d)=0)
    (p:B→O) (t:ZMod (2^n)) :
    (∑j,if π j=i then toC (weave f (v h) (2^h) d (fun y=>(p y:k)) (j-q t)) else 0)=
      toC (weave f (v b) (2^b) (π d) (fun k'=>(Integral.pile (T:=O) π p k':k)) (i-π (q t))) := by
  rw [sum_lift π i (q t) (weave f (v h) (2^h) d (fun y=>(p y:k))),pile_down hv hh π d hd]
  have he : Integral.pile π (fun y=>(p y:k))=(fun k'=>(Integral.pile (T:=O) π p k':k)):=by
    funext j
    rw [Integral.pile,Integral.pile,PadicInt.coe_sum]
    refine sum_congr rfl fun i _=>?_
    by_cases hc:π i=j <;> simp [hc]
  rw [he]

theorem Rebuilt.pile (π:B→+D) (q:ZMod (2^n)→+B)
    {v:ℕ→L} (hv:Compatible f v) (hh:b≤h) (hd:(2:ℕ)^b•(π d)=0)
    {p:B→O} (H:Rebuilt m Z V g ζ q f (v h) h d p) :
    Rebuilt m Z (Integral.pile π V) g ζ (π.comp q) f (v b) b (π d) (Integral.pile π p) := by
  intro i
  have H₁:rebuilt g ζ q f (v h) h d p=(fun j=>Z (local_view m (V j))) := funext H
  have ht:Integral.pile π (rebuilt g ζ q f (v h) h d p) i=Z (local_view m (Integral.pile π V i)):=by
    rw [H₁]
    simp only [Integral.pile,map_sum,apply_ite (local_view m),apply_ite Z,map_zero]
  rw [←ht]
  change _=∑j,if π j=i then ∑t,betaRow g ζ t * toC
    (weave f (v h) (2^h) d (fun y=>(p y:k)) (j-q t)) else 0
  have distribute (j:B) (Y:ZMod (2^n)→C) :
      (if π j=i then ∑t,Y t else 0)=∑t,if π j=i then Y t else 0 := by
    by_cases he:π j=i <;> simp [he]
  simp only [distribute]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [AddMonoidHom.comp_apply]
  rw [←shifted_row π i q hv hh hd p t,mul_sum]
  refine sum_congr rfl fun j _=>?_
  rw [mul_ite,mul_zero]

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
