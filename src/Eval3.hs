module Eval3
  ( eval
  , Env
  )
where

import           AST
import           Monads
import qualified Data.Map.Strict               as M
import           Data.Maybe
import PPLis (renderComm)
import           Data.Strict.Tuple
import           Control.Monad                  ( liftM
                                                , ap
                                                )

-- Entornos
type Env = M.Map Variable Int

-- Entorno nulo
initEnv :: Env
initEnv = M.empty

-- Ejercicio 3.a: Proponer una nueva mónada que  
-- lleve una traza de ejecución (además de manejar errores y estado).
-- y dar su instancia de mónada. Llamarla |StateErrorTrace|. 
newtype StateErrorTrace a =
  StateErrorTrace { runStateErrorTrace :: Env -> (Either Error ( Pair a Env), Trace) } -- En caso de error igualmente se guarda la traza

-- Recuerde agregar las siguientes instancias para calmar al GHC:
instance Functor StateErrorTrace where
  fmap = liftM

instance Applicative StateErrorTrace where
  pure  = return
  (<*>) = ap

instance Monad StateErrorTrace where
  return x = StateErrorTrace (\env -> (Right (x :!: env), []))
  m >>= f = StateErrorTrace (\env -> case runStateErrorTrace m env of
                            (Left e, tr) -> (Left e, tr)
                            (Right (a :!: env'), tr) -> let (r, t) = runStateErrorTrace (f a) env'
                                                                in (r, tr ++ t))

-- Ejercicio 3.c: Dar una instancia de MonadTrace para StateErrorTrace.
instance MonadTrace StateErrorTrace where
    add s = StateErrorTrace (\env -> (Right (() :!: env), s ++ "; "))

-- Ejercicio 3.d: Dar una instancia de MonadError para StateErrorTrace.
instance MonadError StateErrorTrace where
    throw e = StateErrorTrace (\_ -> (Left e, []))

-- Ejercicio 3.e: Dar una instancia de MonadState para StateErrorTrace.
instance MonadState StateErrorTrace where
    lookfor v = StateErrorTrace (\env -> case M.lookup v env of
                                    Nothing -> (Left UndefVar, [])
                                    Just n -> (Right (n :!: env), []))
    update v n = StateErrorTrace (\env -> (Right (() :!: M.insert v n env), []))

-- Ejercicio 3.f: Implementar el evaluador utilizando la monada StateErrorTrace.
-- Evalua un programa en el estado nulo
eval :: Comm -> Either Error (Env, Trace)
eval c = case runStateErrorTrace (stepCommStar c) initEnv of
            (Left e, tr) -> Left e
            (Right (_ :!: env), tr) -> Right (env, tr)

-- Evalua multiples pasos de un comando, hasta alcanzar un Skip
stepCommStar :: (MonadState m, MonadError m, MonadTrace m) => Comm -> m ()
stepCommStar Skip = return ()
stepCommStar c    = stepComm c >>= \c' -> stepCommStar c'

-- Evalua un paso de un comando
stepComm :: (MonadState m, MonadError m, MonadTrace m) => Comm -> m Comm
stepComm Skip = return Skip
stepComm com@(Let var e) = do add (renderComm com)
                              e' <- evalExp e
                              update var e'
                              return Skip
stepComm (Seq Skip c2) = return c2
stepComm (Seq c1 c2) = do c1' <- stepComm c1
                          return (Seq c1' c2)
stepComm com@(IfThenElse b c1 c2) = do add (renderComm com)
                                       b' <- evalExp b
                                       if b' then return c1 else return c2
stepComm com@(Repeat b c) = do add (renderComm com)
                               return (Seq c (IfThenElse b Skip (Repeat b c)))

-- Evalua una expresion 
evalExp :: (MonadState m, MonadError m, MonadTrace m) => Exp a -> m a
evalExp (Const n) = return n
evalExp (Var v) = lookfor v
evalExp (UMinus e) = do n <- evalExp e
                        return (-n)
evalExp (Plus e1 e2) = do n1 <- evalExp e1
                          n2 <- evalExp e2
                          return (n1 + n2)
evalExp (Minus e1 e2) = do n1 <- evalExp e1
                           n2 <- evalExp e2
                           return (n1 - n2)
evalExp (Times e1 e2) = do n1 <- evalExp e1
                           n2 <- evalExp e2
                           return (n1 * n2)
evalExp (Div e1 e2) = do n1 <- evalExp e1
                         n2 <- evalExp e2
                         if (n2 == 0) then throw DivByZero else return (n1 `div` n2)
evalExp BTrue = return True
evalExp BFalse = return False
evalExp (Lt e1 e2) = do n1 <- evalExp e1
                        n2 <- evalExp e2
                        return (n1 < n2)
evalExp (Gt e1 e2) = do n1 <- evalExp e1
                        n2 <- evalExp e2
                        return (n1 > n2)
evalExp (And e1 e2) = do b1 <- evalExp e1
                         b2 <- evalExp e2
                         return (b1 && b2)          
evalExp (Or e1 e2) = do b1 <- evalExp e1
                        b2 <- evalExp e2
                        return (b1 || b2)    
evalExp (Not e) = do b <- evalExp e
                     return (not b)             
evalExp (Eq e1 e2) = do n1 <- evalExp e1
                        n2 <- evalExp e2
                        return (n1 == n2)  
evalExp (NEq e1 e2) = do n1 <- evalExp e1
                         n2 <- evalExp e2
                         return (n1 /= n2) 
evalExp (EAssgn v e) = do n <- evalExp e
                          update v n
                          return n    
evalExp (ESeq e1 e2) = do _ <- evalExp e1
                          evalExp e2   