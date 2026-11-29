import Lean
namespace C5CycleSurgery
set_option maxRecDepth 8192
set_option maxHeartbeats 0
abbrev Mat := Array Int
abbrev Term := List Mat
def ident : Mat := #[1,0,0,1]
def strassen : List Term :=
 [[ident,ident,ident],
  [#[0,0,1,1],#[1,0,0,0],#[0,1,0,-1]],
  [#[1,0,0,0],#[0,1,0,-1],#[0,0,1,1]],
  [#[0,0,0,1],#[-1,0,1,0],#[1,1,0,0]],
  [#[1,1,0,0],#[0,0,0,1],#[-1,0,1,0]],
  [#[-1,0,1,0],#[1,1,0,0],#[0,0,0,1]],
  [#[0,1,0,-1],#[0,0,1,1],#[1,0,0,0]]]
def vec (j:Nat) : Int×Int := if j==0 then (1,0) else (0,1)
def outer (u v:Int×Int) : Mat := #[u.1*v.1,u.1*v.2,u.2*v.1,u.2*v.2]
def openVertex (m:Mat) : List Term := Id.run do
  if m==ident then return strassen
  let piv := ((List.range 4).find? fun i=>m[i]! != 0).getD 0
  let row := piv/2
  let col := piv%2
  let v0 := m[piv]!
  if v0 != 1 && v0 != -1 then return []
  let u : Int×Int := (m[col]!,m[2+col]!)
  let v : Int×Int := (m[2*row]!/v0,m[2*row+1]!/v0)
  if outer u v != m then return []
  return [0,1].flatMap fun p=>[0,1].map fun q=>[outer u (vec p),outer (vec p) (vec q),outer (vec q) v]
def expansion : List Term := strassen.flatMap fun xs => match xs with
  | [] => []
  | a::xs => (openVertex a).map (· ++ xs)
def coords (i n:Nat) : List Nat := (List.range n).map fun j=>(i/4^j)%4
def coeff (ts:List Term) (xs:List Nat) : Int :=
 ts.foldl (fun s t=>s+(t.zip xs).foldl (fun z (m,i)=>z*m[i]!) 1) 0
def cycleCoeff (x:List Nat) : Int :=
 if (x.zip (x.tail++x.take 1)).all (fun (a,b)=>a%2==b/2) then 1 else 0
def check (ts:List Term) (n start length:Nat) : Bool :=
 (List.range length).all fun j => coeff ts (coords (start+j) n)==cycleCoeff (coords (start+j) n)
theorem c3_expansion : strassen.length=7 ∧ check strassen 3 0 64=true := by decide
theorem c5_shape : expansion.length=31 ∧
 expansion.all (fun t => t.length==5 && t.all (fun m=>m.size==4))=true := by decide
theorem block0 : check expansion 5 0 64=true := by decide
theorem block1 : check expansion 5 64 64=true := by decide
theorem block2 : check expansion 5 128 64=true := by decide
theorem block3 : check expansion 5 192 64=true := by decide
theorem block4 : check expansion 5 256 64=true := by decide
theorem block5 : check expansion 5 320 64=true := by decide
theorem block6 : check expansion 5 384 64=true := by decide
theorem block7 : check expansion 5 448 64=true := by decide
theorem block8 : check expansion 5 512 64=true := by decide
theorem block9 : check expansion 5 576 64=true := by decide
theorem block10 : check expansion 5 640 64=true := by decide
theorem block11 : check expansion 5 704 64=true := by decide
theorem block12 : check expansion 5 768 64=true := by decide
theorem block13 : check expansion 5 832 64=true := by decide
theorem block14 : check expansion 5 896 64=true := by decide
theorem block15 : check expansion 5 960 64=true := by decide
private theorem blocks (b:Nat) (hb:b<16) : check expansion 5 (64*b) 64=true := by
  have c : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
theorem c5_uniform (i:Fin 1024) : coeff expansion (coords i.val 5)=cycleCoeff (coords i.val 5) := by
  have hb : i.val/64<16 := (Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt
  have h := blocks (i.val/64) hb
  unfold check at h
  have e := (List.all_eq_true.mp h) (i.val%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have r : 64*(i.val/64)+i.val%64=i.val := by rw [Nat.add_comm]; exact Nat.mod_add_div _ _
  rw [r] at e
  exact beq_iff_eq.mp e
private def encode (x:Fin 5→Fin 4) : Fin 1024 :=
  ⟨(x 0).val+4*(x 1).val+16*(x 2).val+64*(x 3).val+256*(x 4).val, by
    have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt
    have h3 := (x 3).isLt; have h4 := (x 4).isLt; omega⟩
private theorem enc (x:Fin 5→Fin 4) :
 coords (encode x).val 5=[(x 0).val,(x 1).val,(x 2).val,(x 3).val,(x 4).val] := by
  have h0 := (x 0).isLt; have h1 := (x 1).isLt; have h2 := (x 2).isLt
  have h3 := (x 3).isLt; have h4 := (x 4).isLt
  have z0 : (encode x).val / 1 % 4 = (x 0).val := by dsimp [encode]; omega
  have z1 : (encode x).val / 4 % 4 = (x 1).val := by dsimp [encode]; omega
  have z2 : (encode x).val / 16 % 4 = (x 2).val := by dsimp [encode]; omega
  have z3 : (encode x).val / 64 % 4 = (x 3).val := by dsimp [encode]; omega
  have z4 : (encode x).val / 256 % 4 = (x 4).val := by dsimp [encode]; omega
  change [(encode x).val/1%4,(encode x).val/4%4,(encode x).val/16%4,
   (encode x).val/64%4,(encode x).val/256%4]=_
  rw [z0,z1,z2,z3,z4]
theorem c5_every_entry (x:Fin 5→Fin 4) :
 let a := [(x 0).val,(x 1).val,(x 2).val,(x 3).val,(x 4).val]
 coeff expansion a=cycleCoeff a := by
  have h := c5_uniform (encode x)
  rwa [enc] at h
#print axioms c3_expansion
#print axioms c5_shape
#print axioms c5_every_entry
end C5CycleSurgery
