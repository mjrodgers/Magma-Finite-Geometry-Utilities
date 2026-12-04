declare type TightSettingsObj;
declare attributes TightSettingsObj: Threads;
declare attributes RngInt: TightSettingsRec;

SettingsFormat := recformat< Threads : RngIntElt, TimeLimit : RngIntElt >;

function new_obj()
  S := New(TightSettingsObj);
  S`Threads := 0;
  return S;
end function;
SETTINGS := new_obj();            // B: one object, created when the package loads

intrinsic SetThreadsB(n::RngIntElt)
{ Variant B }
  S := SETTINGS;                  // local name for the same object
  S`Threads := n;
end intrinsic;

intrinsic GetThreadsB() -> RngIntElt
{ Variant B }
  return SETTINGS`Threads;
end intrinsic;

function settings_rec()           // C: a record stored on the ring of integers
  Z := Integers();
  if not assigned Z`TightSettingsRec then
    Z`TightSettingsRec := rec< SettingsFormat | Threads := 0, TimeLimit := 0 >;
  end if;
  return Z`TightSettingsRec;
end function;

intrinsic SetThreadsC(n::RngIntElt)
{ Variant C }
  r := settings_rec();
  r`Threads := n;
  Z := Integers();
  Z`TightSettingsRec := r;
end intrinsic;

intrinsic GetThreadsC() -> RngIntElt
{ Variant C }
  r := settings_rec();
  return r`Threads;
end intrinsic;
